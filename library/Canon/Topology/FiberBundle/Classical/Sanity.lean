import Canon.Topology.FiberBundle.Classical
import Canon.Topology.FiberBundle.Classical.Widening.Agreement
import Canon.Topology.FiberBundle.Classical.Widening.ExampleCircleCover
import Canon.Lemmas.Topology.CircleBundle
import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Bundle Set Topology
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace Bundle

section IsFiberBundle

/-- A vector bundle of rank `n` (Mathlib's `FiberBundle` and `VectorBundle` with model
fibre `ℝⁿ`) is a fibre bundle with fibre `ℝⁿ`: its trivializations at the points of `B` serve.
Catches a definition asking for more than local triviality (a global trivialization, a numerable
cover).
Catalogue: ht-def-fiber-bundle-2. -/
theorem isFiberBundle_of_vectorBundle {B : Type*} [TopologicalSpace B] (n : ℕ) (E : B → Type*)
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] :
    IsFiberBundle (EuclideanSpace ℝ (Fin n))
      (TotalSpace.proj : TotalSpace (EuclideanSpace ℝ (Fin n)) E → B) :=
  fun b ↦ ⟨trivializationAt _ E b, mem_baseSet_trivializationAt _ E b⟩

/-- Non-instance: the map from the empty space to a point is not a fibre bundle with fibre a
point, since the fibre over the point is empty. Catches a definition asking for trivializations
only over the image of `p`.
Catalogue: ht-def-fiber-bundle-2. -/
theorem not_isFiberBundle_empty_unit :
    ¬ IsFiberBundle Unit (fun x : Empty ↦ x.elim : Empty → Unit) := by
  intro h
  obtain ⟨e, -⟩ := h ()
  exact (e.toOpenPartialHomeomorph.symm ((), ())).elim

/-- Non-instance: the identity of a point is not a fibre bundle with fibre `Bool`, since its
fibre has one point, not two. Catches a definition that does not tie the fibres to `F`.
Catalogue: ht-def-fiber-bundle-2. -/
theorem not_isFiberBundle_unit_bool : ¬ IsFiberBundle Bool (id : Unit → Unit) := by
  intro h
  obtain ⟨e, he⟩ := h ()
  set f := e.toOpenPartialHomeomorph
  have hmem : ∀ c : Bool, ((), c) ∈ f.target := fun c ↦ by
    rw [show f.target = e.target from rfl, e.target_eq]
    exact ⟨he, trivial⟩
  have key : ((), true) = ((), false) := by
    rw [← f.right_inv (hmem true), ← f.right_inv (hmem false),
      Subsingleton.elim (f.symm ((), true)) (f.symm ((), false))]
  simp at key

end IsFiberBundle

section IsFiberBundleProperties

universe u

variable {B : Type u} [TopologicalSpace B] {F : Type*} [TopologicalSpace F] {Z : Type*}
  [TopologicalSpace Z] {p : Z → B}

/-- Property: the projection of a fibre bundle is continuous, as the source asks of all its
maps. -/
theorem continuous_of_isFiberBundle (hp : IsFiberBundle F p) : Continuous p :=
  hp.continuous

/-- Property (the source's own wording): `p` is a fibre bundle with fibre `F` exactly when it is
continuous and the base is covered by open sets `U i`, each with a homeomorphism from `p⁻¹(U i)`
onto `U i × F` that sends the fibre over each point `b` of `U i` into the slice `{b} × F`. -/
theorem isFiberBundle_iff_open_cover_homeomorph :
    IsFiberBundle F p ↔ Continuous p ∧ ∃ (ι : Type u) (U : ι → Set B)
      (h : ∀ i, p ⁻¹' U i ≃ₜ U i × F),
      (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = univ ∧ ∀ i x, ((h i x).1 : B) = p x :=
  isFiberBundle_iff_exists_homeomorph

/-- Property: every fibre of a fibre bundle with fibre `F` is homeomorphic to `F`. -/
theorem nonempty_homeomorph_fiber_of_isFiberBundle (hp : IsFiberBundle F p) (b : B) :
    Nonempty (p ⁻¹' {b} ≃ₜ F) := by
  obtain ⟨e, he⟩ := hp b
  exact ⟨e.preimageSingletonHomeomorph he⟩

/-- Property: the projection of a fibre bundle with nonempty fibre is onto the base. -/
theorem surjective_of_isFiberBundle [Nonempty F] (hp : IsFiberBundle F p) :
    Function.Surjective p := fun b => by
  obtain ⟨e, he⟩ := hp b
  obtain ⟨z, -, hz⟩ := e.proj_surjOn_baseSet he
  exact ⟨z, hz⟩

/-- Property: the projection of a fibre bundle is an open map. -/
theorem isOpenMap_of_isFiberBundle (hp : IsFiberBundle F p) : IsOpenMap p :=
  isOpenMap_iff_nhds_le.2 fun z => by
    obtain ⟨e, he⟩ := hp (p z)
    exact (e.map_proj_nhds (e.mem_source.2 he)).ge

/-- Property: the projection of a fibre bundle with nonempty fibre is a quotient map: the base
carries the quotient topology of the total space. -/
theorem isQuotientMap_of_isFiberBundle [Nonempty F] (hp : IsFiberBundle F p) :
    IsQuotientMap p :=
  (isOpenMap_of_isFiberBundle hp).isQuotientMap hp.continuous (surjective_of_isFiberBundle hp)

/-- Property: the model fibre may be replaced by a homeomorphic space. -/
theorem isFiberBundle_of_homeomorph_fiber {F' : Type*} [TopologicalSpace F'] (h : F ≃ₜ F')
    (hp : IsFiberBundle F p) : IsFiberBundle F' p := fun b => by
  obtain ⟨e, he⟩ := hp b
  exact ⟨e.transFiberHomeomorph h, he⟩

/-- Property: over a nonempty base the fibre is determined up to homeomorphism: if `p` is a fibre
bundle with fibre `F` and with fibre `F'`, then `F` and `F'` are homeomorphic. -/
theorem nonempty_homeomorph_of_isFiberBundle [Nonempty B] {F' : Type*} [TopologicalSpace F']
    (hp : IsFiberBundle F p) (hp' : IsFiberBundle F' p) : Nonempty (F ≃ₜ F') := by
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨e⟩ := nonempty_homeomorph_fiber_of_isFiberBundle hp b
  obtain ⟨e'⟩ := nonempty_homeomorph_fiber_of_isFiberBundle hp' b
  exact ⟨e.symm.trans e'⟩

/-- Property: a bundle with empty fibre is the empty map: `p` is a fibre bundle with fibre the
empty space exactly when the total space is empty. -/
theorem isFiberBundle_empty_iff : IsFiberBundle Empty p ↔ IsEmpty Z := by
  constructor
  · intro hp
    refine ⟨fun z => ?_⟩
    obtain ⟨e, he⟩ := hp (p z)
    exact (e z).2.elim
  · intro hZ b
    have hB : IsEmpty (B × Empty) := ⟨fun x => x.2.elim⟩
    exact ⟨{ toOpenPartialHomeomorph := (Homeomorph.empty : Z ≃ₜ B × Empty).toOpenPartialHomeomorph
             baseSet := univ
             open_baseSet := isOpen_univ
             source_eq := by simp
             target_eq := by simp
             proj_toFun := fun z _ => isEmptyElim z }, mem_univ b⟩

/-- Example: a trivial bundle is a fibre bundle: if a homeomorphism of the total space onto
`B × F` turns `p` into the first projection (Mathlib's `IsHomeomorphicTrivialFiberBundle`), then
`p` is a fibre bundle with fibre `F`. -/
theorem isFiberBundle_of_isHomeomorphicTrivialFiberBundle
    (h : IsHomeomorphicTrivialFiberBundle F p) : IsFiberBundle F p := fun b => by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨e, he⟩ := Trivialization.exists_of_homeomorph (proj := p) φ hφ
  exact ⟨e, he ▸ mem_univ b⟩

/-- Example: the projection of a product `B × F` to `B` is a fibre bundle with fibre `F`. -/
theorem isFiberBundle_fst : IsFiberBundle F (Prod.fst : B × F → B) :=
  isFiberBundle_of_isHomeomorphicTrivialFiberBundle (isHomeomorphicTrivialFiberBundle_fst F)

/-- Example: a homeomorphism is a fibre bundle whose fibre is a point. -/
theorem isFiberBundle_unit_homeomorph (h : Z ≃ₜ B) : IsFiberBundle Unit h :=
  isFiberBundle_of_isHomeomorphicTrivialFiberBundle
    ⟨h.trans (Homeomorph.prodPUnit B).symm, fun _ => rfl⟩

/-- Property: composing with homeomorphisms of the total space and of the base keeps a fibre
bundle a fibre bundle. -/
theorem isFiberBundle_comp_homeomorph {Z' B' : Type*} [TopologicalSpace Z'] [TopologicalSpace B']
    (hp : IsFiberBundle F p) (g : Z' ≃ₜ Z) (h : B ≃ₜ B') : IsFiberBundle F (h ∘ p ∘ g) :=
  fun b' => by
    obtain ⟨e, he⟩ := hp (h.symm b')
    exact ⟨(e.compHomeomorph g).homeomorphComp h, he⟩

/-- Property: local trivialisations may be read with the actual fibres: every point `b` of the
base of a fibre bundle lies in the base set of a trivialisation whose fibre is `p⁻¹(b)`. -/
theorem exists_trivialization_preimage_of_isFiberBundle (hp : IsFiberBundle F p) (b : B) :
    ∃ e : Trivialization (p ⁻¹' {b}) p, b ∈ e.baseSet := by
  obtain ⟨e, he⟩ := hp b
  obtain ⟨e', he'⟩ := e.exists_preimage_singleton he
  exact ⟨e', he' ▸ he⟩

/-- Property: over a connected base, a map that is locally trivial with the actual fibres is a
fibre bundle whose fibre is any one of them: all the fibres are homeomorphic. -/
theorem isFiberBundle_preimage_of_forall_exists_trivialization [PreconnectedSpace B]
    (hp : ∀ b : B, ∃ e : Trivialization (p ⁻¹' {b}) p, b ∈ e.baseSet) (b₀ : B) :
    IsFiberBundle (p ⁻¹' {b₀}) p := fun b => by
  obtain ⟨e, he⟩ := hp b
  obtain ⟨φ⟩ := Trivialization.nonempty_homeomorph_fiber hp b b₀
  exact ⟨e.transFiberHomeomorph φ, he⟩

/-- Example: a fibre bundle in Mathlib's sense, a family of spaces `E b` with a chosen atlas of
trivialisations (`FiberBundle F E`), has a projection that is a fibre bundle with fibre `F`. -/
theorem isFiberBundle_proj_of_fiberBundle (E : B → Type*) [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] :
    IsFiberBundle F (TotalSpace.proj : TotalSpace F E → B) :=
  fun b => ⟨trivializationAt F E b, mem_baseSet_trivializationAt F E b⟩

end IsFiberBundleProperties

section IsFiberBundleExamples

/-- Example of a bundle that is locally trivial but not trivial: the covering of the circle by
the line, `ℝ → ℝ / ℤ`, is a fibre bundle with fibre the discrete space `ℤ`, and it has no
trivialisation over the whole circle. -/
theorem isFiberBundle_int_coe_addCircle_and_not_trivial :
    IsFiberBundle ℤ ((↑) : ℝ → AddCircle (1 : ℝ)) ∧
      ¬ ∃ e : Trivialization ℤ ((↑) : ℝ → AddCircle (1 : ℝ)), e.baseSet = univ :=
  ⟨CircleCoverExample.isFiberBundle_coe, CircleCoverExample.not_exists_trivialization_univ⟩

/-- Non-example: the covering of the circle by the line is not a fibre bundle with fibre a
point: its fibres are infinite. -/
theorem not_isFiberBundle_unit_coe_addCircle :
    ¬ IsFiberBundle Unit ((↑) : ℝ → AddCircle (1 : ℝ)) :=
  CircleCoverExample.not_isFiberBundle_unit

/-- Example: the `n`-th power map of the unit circle, `n ≠ 0`, is a fibre bundle whose fibre is
the set of the `n`-th roots of unity. -/
theorem isFiberBundle_circle_zpow {n : ℤ} (hn : n ≠ 0) :
    IsFiberBundle ((fun z : Circle => z ^ n) ⁻¹' {1}) (fun z : Circle => z ^ n) :=
  isFiberBundle_preimage_of_forall_exists_trivialization
    (fun b => Circle.exists_trivialization_zpow hn b) 1

/-- Non-example: a map that is not onto is not a fibre bundle with a nonempty fibre: the
squaring map of the real line misses the negative numbers. -/
theorem not_isFiberBundle_sq_real (F : Type*) [TopologicalSpace F] [Nonempty F] :
    ¬ IsFiberBundle F (fun x : ℝ => x ^ 2) := fun h => by
  obtain ⟨x, hx⟩ := surjective_of_isFiberBundle h (-1)
  have : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  simp only at hx
  linarith

/-- Non-example: a branched covering is not a fibre bundle.  The squaring map of the complex
plane is onto and open, and its fibre over every point but `0` has two points, yet it is not a
fibre bundle with fibre `F` for any space `F`: the fibre over `0` is a single point and the
fibre over `1` is not. -/
theorem not_isFiberBundle_sq_complex (F : Type*) [TopologicalSpace F] :
    ¬ IsFiberBundle F (fun z : ℂ => z ^ 2) := fun h => by
  obtain ⟨e₀⟩ := nonempty_homeomorph_fiber_of_isFiberBundle h 0
  obtain ⟨e₁⟩ := nonempty_homeomorph_fiber_of_isFiberBundle h 1
  let φ := e₁.trans e₀.symm
  have h1 : ((1 : ℂ)) ^ 2 = 1 := one_pow 2
  have h2 : ((-1 : ℂ)) ^ 2 = 1 := by norm_num
  have hsub : ∀ a b : (fun z : ℂ => z ^ 2) ⁻¹' {0}, a = b := fun a b => by
    have ha : (a : ℂ) ^ 2 = 0 := a.2
    have hb : (b : ℂ) ^ 2 = 0 := b.2
    exact Subtype.ext (((pow_eq_zero_iff two_ne_zero).1 ha).trans
      ((pow_eq_zero_iff two_ne_zero).1 hb).symm)
  have := φ.injective (hsub (φ ⟨1, h1⟩) (φ ⟨-1, h2⟩))
  have h3 : (1 : ℂ) = -1 := congrArg Subtype.val this
  norm_num at h3

/-- Non-example: a constant map to a space with two points is not a fibre bundle with a nonempty
fibre. -/
theorem not_isFiberBundle_const_bool (F : Type*) [TopologicalSpace F] [Nonempty F] :
    ¬ IsFiberBundle F (fun _ : Unit => true) := fun h => by
  obtain ⟨x, hx⟩ := surjective_of_isFiberBundle h false
  exact Bool.noConfusion hx

/-- Non-example: in particular the squaring map of the complex plane is not a fibre bundle with
fibre a point, although the plane is homeomorphic to the product of the plane and a point: the
homeomorphisms of a bundle must respect the projection.  Catches a definition that forgets this. -/
theorem not_isFiberBundle_unit_sq_complex : ¬ IsFiberBundle Unit (fun z : ℂ => z ^ 2) :=
  not_isFiberBundle_sq_complex Unit

/-- Example: the covering of the circle by the line is a fibre bundle with fibre `ℤ`.  Catches a
definition that asks for one trivialisation over the whole base. -/
theorem isFiberBundle_int_coe_addCircle : IsFiberBundle ℤ ((↑) : ℝ → AddCircle (1 : ℝ)) :=
  CircleCoverExample.isFiberBundle_coe

/-- Non-example: a continuous bijection that is not a homeomorphism is not a fibre bundle with
fibre a point, although each of its fibres is a point.  The map from the discrete space with two
points to the Sierpiński space (the truth values, in which `{True}` is open and `{False}` is
not) is not open.  Catches a definition that only asks the fibres to be homeomorphic to `F`. -/
theorem not_isFiberBundle_unit_sierpinski :
    ¬ IsFiberBundle Unit (fun b : Bool => (b = true)) := fun h => by
  have hopen : IsOpen ((fun b : Bool => (b = true)) '' {false}) :=
    isOpenMap_of_isFiberBundle h _ (isOpen_discrete _)
  have hmem : (fun b : Bool => (b = true)) '' {false} ∈ 𝓝 False :=
    hopen.mem_nhds ⟨false, rfl, by simp⟩
  rw [nhds_false, Filter.mem_top] at hmem
  have hT : True ∈ (fun b : Bool => (b = true)) '' {false} := hmem ▸ mem_univ True
  obtain ⟨b, hb, hbT⟩ := hT
  rw [mem_singleton_iff] at hb
  subst hb
  simp at hbT

end IsFiberBundleExamples

section Metric

variable (B : Type*) (V : Type*) [NormedAddCommGroup V]

/-- The sphere bundle of the trivial bundle `B × V` is `B × S(V)`, `S(V)` the unit sphere.
Catches the closed disk (`‖v‖ ≤ 1`) or the complement of the zero section in place of the sphere.
Catalogue: ht-def-sphere-bundle. -/
theorem sphereBundle_trivial_homeomorph [TopologicalSpace B] :
    Nonempty (sphereBundle V (Trivial B V) ≃ₜ B × Metric.sphere (0 : V) 1) :=
  ⟨((Trivial.homeomorphProd B V).subtype
      (q := fun x ↦ x ∈ (univ : Set B) ×ˢ Metric.sphere (0 : V) 1) fun p ↦ by
        simp only [mem_prod, mem_univ, true_and, mem_sphere_zero_iff_norm]
        exact Iff.rfl).trans
    ((Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ B).prodCongr (Homeomorph.refl _)))⟩

/-- The disk bundle of the trivial bundle `B × V` is `B × D(V)`, `D(V)` the closed unit
ball. Catches the open ball (`‖v‖ < 1`) or the sphere in place of the closed disk.
Catalogue: ht-def-disk-bundle-d-e. -/
theorem unitDiskBundle_trivial_homeomorph [TopologicalSpace B] :
    Nonempty (unitDiskBundle V (Trivial B V) ≃ₜ B × Metric.closedBall (0 : V) 1) :=
  ⟨((Trivial.homeomorphProd B V).subtype
      (q := fun x ↦ x ∈ (univ : Set B) ×ˢ Metric.closedBall (0 : V) 1) fun p ↦ by
        simp only [mem_prod, mem_univ, true_and, mem_closedBall_zero_iff]
        exact Iff.rfl).trans
    ((Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ B).prodCongr (Homeomorph.refl _)))⟩

variable {B} (F : Type*) (E : B → Type*) [∀ b, NormedAddCommGroup (E b)]

/-- Degenerate case: the sphere bundle of a bundle of rank `0` (all fibres zero) is empty.
Catches `‖v‖ ≤ 1` or `‖v‖ < 1` in place of `‖v‖ = 1`.
Catalogue: ht-def-sphere-bundle. -/
theorem sphereBundle_eq_empty_of_subsingleton [∀ b, Subsingleton (E b)] :
    sphereBundle F E = ∅ := by
  ext p
  simp [sphereBundle, Subsingleton.elim p.2 0]

/-- The sphere bundle is contained in the disk bundle: the disks are closed. Catches the open
disk `‖v‖ < 1`.
Catalogue: ht-def-disk-bundle-d-e. -/
theorem sphereBundle_subset_unitDiskBundle : sphereBundle F E ⊆ unitDiskBundle F E :=
  fun _ hp ↦ le_of_eq hp

/-- Test (the straight-line deformation retraction of `D(E)` onto the zero section stays in
`D(E)`): for `p ∈ D(E)` and `t ∈ [0, 1]`, `t • p ∈ D(E)`; at `t = 0` this is the zero section.
Catches the sphere bundle, or an annulus, in place of the disk.
Catalogue: ht-def-disk-bundle-d-e. -/
theorem smul_mem_unitDiskBundle [∀ b, NormedSpace ℝ (E b)] {p : TotalSpace F E}
    (hp : p ∈ unitDiskBundle F E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (⟨p.proj, t • p.2⟩ : TotalSpace F E) ∈ unitDiskBundle F E := by
  change ‖t • p.2‖ ≤ 1
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_one₀ ht.2 (norm_nonneg _) hp

end Metric

/-- In a real vector bundle with a continuous fibre metric, normalising `v ↦ v / ‖v‖` is
continuous on the nonzero vectors. -/
theorem continuous_normalize_of_riemannian {B : Type*} [TopologicalSpace B] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (E : B → Type*)
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] :
    Continuous fun v : {v : TotalSpace F E // v.2 ≠ 0} ↦
      (⟨v.1.proj, ((‖v.1.2‖⁻¹ : ℝ) : ℝ) • v.1.2⟩ : TotalSpace F E) := by
  have hin : Continuous fun v : TotalSpace F E ↦ (inner ℝ v.2 v.2 : ℝ) :=
    Continuous.inner_bundle (b := TotalSpace.proj) (v := fun v ↦ v.2) (w := fun v ↦ v.2)
      continuous_id continuous_id
  have hnorm : Continuous fun v : TotalSpace F E ↦ ‖v.2‖ := by
    convert hin.sqrt using 1
    funext v
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [continuous_iff_continuousAt]
  intro v
  rw [FiberBundle.continuousAt_totalSpace F]
  refine ⟨((FiberBundle.continuous_proj F E).comp continuous_subtype_val).continuousAt, ?_⟩
  set e := trivializationAt F E v.1.proj
  have he : ContinuousAt (fun x : {v : TotalSpace F E // v.2 ≠ 0} ↦ (e x.1).2) v :=
    (continuous_snd.continuousAt.comp (e.continuousOn_toFun.continuousAt
      (e.open_source.mem_nhds (FiberBundle.mem_trivializationAt_proj_source)))).comp
      continuous_subtype_val.continuousAt
  have hc : ContinuousAt (fun x : {v : TotalSpace F E // v.2 ≠ 0} ↦ ‖x.1.2‖⁻¹) v :=
    ((hnorm.comp continuous_subtype_val).continuousAt).inv₀ (norm_ne_zero_iff.2 v.2)
  refine (hc.smul he).congr ?_
  have hU : ∀ᶠ x : {v : TotalSpace F E // v.2 ≠ 0} in 𝓝 v, x.1.proj ∈ e.baseSet :=
    ((FiberBundle.continuous_proj F E).comp continuous_subtype_val).continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F E v.1.proj))
  filter_upwards [hU] with x hx
  exact ((e.linear ℝ hx).map_smul _ _).symm

/-- Over a nontrivially normed field, the quotient map `V ∖ 0 → ℙ(V)` is open. -/
theorem projectivization_isOpenMap_mk' (𝕜 : Type*) [NontriviallyNormedField 𝕜] (V : Type*)
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] :
    IsOpenMap (Projectivization.mk' 𝕜 : {v : V // v ≠ 0} → ℙ 𝕜 V) := by
  have hq : IsQuotientMap (Projectivization.mk' 𝕜 : {v : V // v ≠ 0} → ℙ 𝕜 V) :=
    isQuotientMap_quotient_mk'
  intro U hU
  have hpre : Projectivization.mk' 𝕜 ⁻¹' (Projectivization.mk' 𝕜 '' U) = ⋃ a : 𝕜ˣ,
      (fun w : {v : V // v ≠ 0} ↦
        (⟨(a : 𝕜) • (w : V), smul_ne_zero a.ne_zero w.2⟩ : {v : V // v ≠ 0})) ⁻¹' U := by
    ext w
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨u, hu, huw⟩
      rw [Projectivization.mk'_eq_mk, Projectivization.mk'_eq_mk,
        Projectivization.mk_eq_mk_iff] at huw
      obtain ⟨a, ha⟩ := huw
      refine ⟨a, ?_⟩
      rwa [show (⟨(a : 𝕜) • (w : V), smul_ne_zero a.ne_zero w.2⟩ : {v : V // v ≠ 0}) = u from
        Subtype.ext ha]
    · rintro ⟨a, ha⟩
      refine ⟨_, ha, ?_⟩
      rw [Projectivization.mk'_eq_mk, Projectivization.mk'_eq_mk, Projectivization.mk_eq_mk_iff]
      exact ⟨a, rfl⟩
  rw [← hq.isOpen_preimage, hpre]
  exact isOpen_iUnion fun a ↦ hU.preimage
    ((continuous_const.smul continuous_subtype_val).subtype_mk _)

section Projective

/-- For the trivial bundle `B × V` over a real normed space `V`, `P(E) ≅ B × ℙ(V)` (for
`V = ℝⁿ`, `B × RPⁿ⁻¹`). The quotient map `V ∖ 0 → ℙ(V)` is open, so `id × (v ↦ [v])` is a quotient
map. Catches a topology on `P(E)` other than the quotient topology of `E ∖ 0` (discrete,
indiscrete, or induced by the projection alone).
Catalogue: ht-def-projective-bundle-p-e. -/
theorem projectiveBundle_trivial_homeomorph (B : Type*) [TopologicalSpace B] (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Nonempty (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ (Trivial B V)) ≃ₜ B × ℙ ℝ V) := by
  have hq : IsQuotientMap (Projectivization.mk' ℝ : {v : V // v ≠ 0} → ℙ ℝ V) :=
    isQuotientMap_quotient_mk'
  have hopen : IsOpenMap (Projectivization.mk' ℝ : {v : V // v ≠ 0} → ℙ ℝ V) := by
    intro U hU
    have hpre : Projectivization.mk' ℝ ⁻¹' (Projectivization.mk' ℝ '' U) = ⋃ a : ℝˣ,
        (fun w : {v : V // v ≠ 0} ↦
          (⟨(a : ℝ) • (w : V), smul_ne_zero a.ne_zero w.2⟩ : {v : V // v ≠ 0})) ⁻¹' U := by
      ext w
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨u, hu, huw⟩
        rw [Projectivization.mk'_eq_mk, Projectivization.mk'_eq_mk,
          Projectivization.mk_eq_mk_iff] at huw
        obtain ⟨a, ha⟩ := huw
        refine ⟨a, ?_⟩
        rwa [show (⟨(a : ℝ) • (w : V), smul_ne_zero a.ne_zero w.2⟩ : {v : V // v ≠ 0}) = u from
          Subtype.ext ha]
      · rintro ⟨a, ha⟩
        refine ⟨_, ha, ?_⟩
        rw [Projectivization.mk'_eq_mk, Projectivization.mk'_eq_mk, Projectivization.mk_eq_mk_iff]
        exact ⟨a, rfl⟩
    rw [← hq.isOpen_preimage, hpre]
    exact isOpen_iUnion fun a ↦ hU.preimage
      ((continuous_const.smul continuous_subtype_val).subtype_mk _)
  have hq2 : IsOpenQuotientMap
      (Prod.map id (Projectivization.mk' ℝ) : B × {v : V // v ≠ 0} → B × ℙ ℝ V) :=
    ⟨Function.surjective_id.prodMap hq.surjective, continuous_id.prodMap hq.continuous,
      IsOpenMap.id.prodMap hopen⟩
  have hΦ : Continuous fun v : {v : TotalSpace V (Trivial B V) // v.2 ≠ 0} ↦
      (v.1.proj, (⟨v.1.2, v.2⟩ : {w : V // w ≠ 0})) := by
    have h : Continuous fun v : {v : TotalSpace V (Trivial B V) // v.2 ≠ 0} ↦
        Trivial.homeomorphProd B V v.1 :=
      (Trivial.homeomorphProd B V).continuous.comp continuous_subtype_val
    exact (continuous_fst.comp h).prodMk ((continuous_snd.comp h).subtype_mk _)
  have hΨ : Continuous fun x : B × {w : V // w ≠ 0} ↦
      (⟨⟨x.1, x.2.1⟩, x.2.2⟩ : {v : TotalSpace V (Trivial B V) // v.2 ≠ 0}) :=
    ((Trivial.homeomorphProd B V).symm.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  let e : TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ (Trivial B V)) ≃ B × ℙ ℝ V :=
    { toFun := fun p ↦ (p.proj, p.2)
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmk : Continuous (ProjectiveBundle.mk : {v : TotalSpace V (Trivial B V) // v.2 ≠ 0} →
      TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ (Trivial B V))) := continuous_coinduced_rng
  exact ⟨⟨e, continuous_coinduced_dom.2 (hq2.continuous.comp hΦ),
    hq2.continuous_comp_iff.1 (hmk.comp hΨ)⟩⟩

/-- Degenerate case: the projective bundle of a bundle of rank `0` is empty (a zero vector space
has no lines). Catches a fibre containing the zero subspace or the zero vector.
Catalogue: ht-def-projective-bundle-p-e. -/
theorem isEmpty_projectiveBundle_of_subsingleton {B : Type*} (K : Type*) [DivisionRing K]
    {F : Type*} [AddCommGroup F] [Module K F] (E : B → Type*) [∀ b, AddCommGroup (E b)]
    [∀ b, Module K (E b)] [∀ b, Subsingleton (E b)] :
    IsEmpty (TotalSpace (ℙ K F) (ProjectiveBundle K E)) :=
  ⟨fun p ↦ Projectivization.rep_nonzero (K := K) (V := E p.proj) p.2 (Subsingleton.elim _ _)⟩

/-- A unit vector is not zero: `S(E)` misses the zero section, so `S(E) ⊆ E ∖ 0`. Catches the
closed disk `‖v‖ ≤ 1` in place of the sphere.
Catalogue: ht-def-sphere-bundle. -/
theorem ne_zero_of_mem_sphereBundle {B : Type*} {F : Type*} {E : B → Type*}
    [∀ b, NormedAddCommGroup (E b)] {v : TotalSpace F E} (hv : v ∈ sphereBundle F E) :
    v.2 ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [show ‖v.2‖ = 1 from hv]; exact one_ne_zero)

/-- Hatcher's fibres of `S(E) → P(E)`: two unit vectors `x, y` of one fibre give the same point of
`P(E)` exactly when `y = c • x` for a scalar `c` of norm `1` (`c = ±1` over `ℝ`, `c ∈ S¹` over
`ℂ`). So `P(E)` is, as a set, `S(E)` modulo the unit scalars. Catches lines taken modulo positive
scalars only (rays), or points of `P(E)` that tell unit vectors apart.
Catalogue: ht-def-projective-bundle-p-e. -/
theorem projectiveBundle_mk_eq_mk_iff_unit {B : Type*} (𝕜 : Type*) [RCLike 𝕜] {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (E : B → Type*)
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace 𝕜 (E b)] (b : B) (x y : E b)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (ProjectiveBundle.mk (K := 𝕜) ⟨⟨b, x⟩, norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)⟩ :
        TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E)) =
      ProjectiveBundle.mk ⟨⟨b, y⟩, norm_ne_zero_iff.1 (by rw [hy]; exact one_ne_zero)⟩ ↔
      ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • x := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hy]; exact one_ne_zero)
  constructor
  · intro h
    have h' : (Projectivization.mk 𝕜 x hx0 : ℙ 𝕜 (E b)) = Projectivization.mk 𝕜 y hy0 :=
      (TotalSpace.mk_inj (E := ProjectiveBundle 𝕜 E) (b := b)).1 h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' 𝕜 y x hy0 hx0).1 h'.symm
    refine ⟨a, ?_, ha.symm⟩
    have := congrArg norm ha
    rwa [norm_smul, hx, hy, mul_one] at this
  · rintro ⟨c, -, hc⟩
    have h' : (Projectivization.mk 𝕜 y hy0 : ℙ 𝕜 (E b)) = Projectivization.mk 𝕜 x hx0 :=
      (Projectivization.mk_eq_mk_iff' 𝕜 y x hy0 hx0).2 ⟨c, hc.symm⟩
    exact congrArg (TotalSpace.mk (E := ProjectiveBundle 𝕜 E) b) h'.symm

/-- Hatcher's topology: for a fibrewise inner-product bundle over `𝕜 = ℝ` or `ℂ` on which
`v ↦ v / ‖v‖` is continuous on `E ∖ 0`, the topology of `P(E)` (the quotient topology of `E ∖ 0`)
equals the quotient topology of the sphere bundle `S(E)` under `v ↦ [v]`, whose fibres are the
orbits of the unit scalars (`Bundle.projectiveBundle_mk_eq_mk_iff_unit`). Catches a topology on
`P(E)` finer or coarser than the quotient one (discrete, indiscrete, induced by the projection).
Catalogue: ht-def-projective-bundle-p-e. -/
theorem projectiveBundle_topologicalSpace_eq_coinduced_sphereBundle {B : Type*} (𝕜 : Type*)
    [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (E : B → Type*)
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace 𝕜 (E b)]
    [TopologicalSpace (TotalSpace F E)]
    (hn : Continuous fun v : {v : TotalSpace F E // v.2 ≠ 0} ↦
      (⟨v.1.proj, ((‖v.1.2‖⁻¹ : ℝ) : 𝕜) • v.1.2⟩ : TotalSpace F E)) :
    (ProjectiveBundle.TotalSpace.topologicalSpace :
        TopologicalSpace (TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E))) =
      TopologicalSpace.coinduced (fun v : sphereBundle F E ↦
        (ProjectiveBundle.mk (K := 𝕜) ⟨v.1, Bundle.ne_zero_of_mem_sphereBundle v.2⟩ :
          TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E))) inferInstance := by
  have hi : Continuous fun v : sphereBundle F E ↦
      (⟨v.1, Bundle.ne_zero_of_mem_sphereBundle v.2⟩ : {v : TotalSpace F E // v.2 ≠ 0}) :=
    continuous_subtype_val.subtype_mk _
  have hr1 : ∀ v : {v : TotalSpace F E // v.2 ≠ 0},
      (⟨v.1.proj, ((‖v.1.2‖⁻¹ : ℝ) : 𝕜) • v.1.2⟩ : TotalSpace F E) ∈ sphereBundle F E := by
    intro v
    change ‖((‖v.1.2‖⁻¹ : ℝ) : 𝕜) • v.1.2‖ = 1
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2)]
  have hr : Continuous fun v : {v : TotalSpace F E // v.2 ≠ 0} ↦
      (⟨_, hr1 v⟩ : sphereBundle F E) := hn.subtype_mk _
  have hmk : ∀ v : {v : TotalSpace F E // v.2 ≠ 0},
      (ProjectiveBundle.mk (K := 𝕜) ⟨_, Bundle.ne_zero_of_mem_sphereBundle (hr1 v)⟩ :
        TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E)) = ProjectiveBundle.mk v := by
    intro v
    have h' : (Projectivization.mk 𝕜 (((‖v.1.2‖⁻¹ : ℝ) : 𝕜) • v.1.2)
        (Bundle.ne_zero_of_mem_sphereBundle (hr1 v)) : ℙ 𝕜 (E v.1.proj)) =
        Projectivization.mk 𝕜 v.1.2 v.2 :=
      (Projectivization.mk_eq_mk_iff' 𝕜 _ _ _ _).2 ⟨((‖v.1.2‖⁻¹ : ℝ) : 𝕜), rfl⟩
    exact congrArg (TotalSpace.mk (E := ProjectiveBundle 𝕜 E) v.1.proj) h'
  ext U
  rw [isOpen_coinduced]
  constructor
  · intro h
    have h2 : IsOpen ((ProjectiveBundle.mk (K := 𝕜) (E := E) (F := F)) ⁻¹' U) := h
    exact h2.preimage hi
  · intro h
    have h3 := h.preimage hr
    change IsOpen ((ProjectiveBundle.mk (K := 𝕜) (E := E) (F := F)) ⁻¹' U)
    convert h3 using 1
    ext v
    simp only [mem_preimage]
    rw [hmk v]

/-- Hatcher's topology in the vector-bundle regime: for a real vector bundle with a continuous
fibre metric (Mathlib's `IsContinuousRiemannianBundle`), the topology of `P(E)` is the quotient
topology of `S(E)` by the unit scalars `±1`. Catches a topology on `P(E)` other than the quotient
one.
Catalogue: ht-def-projective-bundle-p-e. -/
theorem projectiveBundle_topologicalSpace_eq_coinduced_sphereBundle_of_riemannian {B : Type*}
    [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (E : B → Type*) [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] :
    (ProjectiveBundle.TotalSpace.topologicalSpace :
        TopologicalSpace (TotalSpace (ℙ ℝ F) (ProjectiveBundle ℝ E))) =
      TopologicalSpace.coinduced (fun v : sphereBundle F E ↦
        (ProjectiveBundle.mk (K := ℝ) ⟨v.1, Bundle.ne_zero_of_mem_sphereBundle v.2⟩ :
          TotalSpace (ℙ ℝ F) (ProjectiveBundle ℝ E))) inferInstance :=
  Bundle.projectiveBundle_topologicalSpace_eq_coinduced_sphereBundle ℝ E
    (Bundle.continuous_normalize_of_riemannian E)

/-- Hatcher's local triviality: for a vector bundle `E` with model fibre `F` over `𝕜` (Mathlib's
`FiberBundle` and `VectorBundle`; `𝕜 = ℝ` or `ℂ`, any rank), the projection `P(E) → B` is a fibre
bundle with fibre `ℙ 𝕜 F` (`RPⁿ⁻¹` or `CPⁿ⁻¹` for `F = 𝕜ⁿ`): over the base set `U` of a linear
trivialization `p⁻¹(U) ≅ U × F` of `E`, the map `(b, [v]) ↦ (b, [e_b v])` is a trivialization of
`P(E)`. Catches a topology on `P(E)` that is not locally a product (discrete over a connected `B`,
indiscrete, induced by the projection alone).
Catalogue: ht-def-projective-bundle-p-e. -/
theorem isFiberBundle_projectiveBundle {B : Type*} [TopologicalSpace B] (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (E : B → Type*) [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] :
    IsFiberBundle (ℙ 𝕜 F)
      (TotalSpace.proj : TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E) → B) := by
  classical
  intro b₀
  set e := trivializationAt F E b₀
  let mkq : {v : TotalSpace F E // v.2 ≠ 0} → TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E) :=
    ProjectiveBundle.mk
  let fwd : TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E) → B × ℙ 𝕜 F := fun p ↦
    (p.proj, if h : p.proj ∈ e.baseSet then
        Projectivization.map (e.linearEquivAt 𝕜 p.proj h : E p.proj →ₗ[𝕜] F)
          (e.linearEquivAt 𝕜 p.proj h).injective p.2
      else Projectivization.map ((trivializationAt F E p.proj).linearEquivAt 𝕜 p.proj
          (FiberBundle.mem_baseSet_trivializationAt F E p.proj) : E p.proj →ₗ[𝕜] F)
          (LinearEquiv.injective _) p.2)
  let inv : B × ℙ 𝕜 F → TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E) := fun x ↦
    ⟨x.1, if h : x.1 ∈ e.baseSet then
        Projectivization.map ((e.linearEquivAt 𝕜 x.1 h).symm : F →ₗ[𝕜] E x.1)
          (e.linearEquivAt 𝕜 x.1 h).symm.injective x.2
      else Projectivization.map (((trivializationAt F E x.1).linearEquivAt 𝕜 x.1
          (FiberBundle.mem_baseSet_trivializationAt F E x.1)).symm : F →ₗ[𝕜] E x.1)
          (LinearEquiv.injective _) x.2⟩
  have hmkq : IsQuotientMap mkq := by
    refine ⟨⟨rfl⟩, fun p ↦ ⟨⟨⟨p.proj, (show ℙ 𝕜 (E p.proj) from p.2).rep⟩,
      Projectivization.rep_nonzero _⟩, ?_⟩⟩
    exact congrArg (TotalSpace.mk (E := ProjectiveBundle 𝕜 E) p.proj)
      (Projectivization.mk_rep (show ℙ 𝕜 (E p.proj) from p.2))
  have hS : IsOpen (TotalSpace.proj ⁻¹' e.baseSet :
      Set (TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E))) := by
    rw [hmkq.isOpen_preimage.symm]
    exact e.open_baseSet.preimage ((FiberBundle.continuous_proj F E).comp continuous_subtype_val)
  have hT : IsOpen (e.baseSet ×ˢ (univ : Set (ℙ 𝕜 F))) := e.open_baseSet.prod isOpen_univ
  have hq2 : IsOpenQuotientMap
      (Prod.map id (Projectivization.mk' 𝕜) : B × {v : F // v ≠ 0} → B × ℙ 𝕜 F) :=
    ⟨Function.surjective_id.prodMap (isQuotientMap_quotient_mk' (X := {v : F // v ≠ 0})
        (s := _)).surjective,
      continuous_id.prodMap continuous_quotient_mk',
      IsOpenMap.id.prodMap (Bundle.projectivization_isOpenMap_mk' 𝕜 F)⟩
  have hfwd : ∀ (b : B) (hb : b ∈ e.baseSet) (v : E b) (hv : v ≠ 0),
      fwd ⟨b, Projectivization.mk 𝕜 v hv⟩ =
        (b, Projectivization.mk 𝕜 (e.linearEquivAt 𝕜 b hb v)
          ((LinearEquiv.map_ne_zero_iff _).2 hv)) := by
    intro b hb v hv
    simp only [fwd, dif_pos hb]
    rfl
  have hinv : ∀ (b : B) (hb : b ∈ e.baseSet) (w : F) (hw : w ≠ 0),
      inv (b, Projectivization.mk 𝕜 w hw) =
        ⟨b, Projectivization.mk 𝕜 ((e.linearEquivAt 𝕜 b hb).symm w)
          ((LinearEquiv.map_ne_zero_iff _).2 hw)⟩ := by
    intro b hb w hw
    refine congrArg (TotalSpace.mk (E := ProjectiveBundle 𝕜 E) b) ?_
    change (if h : b ∈ e.baseSet then
        Projectivization.map ((e.linearEquivAt 𝕜 b h).symm : F →ₗ[𝕜] E b)
          (e.linearEquivAt 𝕜 b h).symm.injective (Projectivization.mk 𝕜 w hw)
      else Projectivization.map (((trivializationAt F E b).linearEquivAt 𝕜 b
          (FiberBundle.mem_baseSet_trivializationAt F E b)).symm : F →ₗ[𝕜] E b)
          (LinearEquiv.injective _) (Projectivization.mk 𝕜 w hw)) = _
    rw [dif_pos hb]
    rfl
  refine ⟨{
    toFun := fwd
    invFun := inv
    source := TotalSpace.proj ⁻¹' e.baseSet
    target := e.baseSet ×ˢ univ
    map_source' := fun p hp ↦ ⟨hp, mem_univ _⟩
    map_target' := fun x hx ↦ hx.1
    left_inv' := ?_
    right_inv' := ?_
    open_source := hS
    open_target := hT
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    baseSet := e.baseSet
    open_baseSet := e.open_baseSet
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun p _ ↦ rfl }, FiberBundle.mem_baseSet_trivializationAt F E b₀⟩
  · rintro ⟨b, L⟩ (hb : b ∈ e.baseSet)
    obtain ⟨v, hv, rfl⟩ : ∃ (v : E b) (hv : v ≠ 0), Projectivization.mk 𝕜 v hv = L :=
      ⟨_, Projectivization.rep_nonzero (show ℙ 𝕜 (E b) from L),
        Projectivization.mk_rep (show ℙ 𝕜 (E b) from L)⟩
    change inv (fwd ⟨b, Projectivization.mk 𝕜 v hv⟩) = ⟨b, Projectivization.mk 𝕜 v hv⟩
    rw [hfwd b hb v hv, hinv b hb _ _]
    simp only [LinearEquiv.symm_apply_apply]
  · rintro ⟨b, L⟩ ⟨hb, -⟩
    obtain ⟨w, hw, rfl⟩ : ∃ (w : F) (hw : w ≠ 0), Projectivization.mk 𝕜 w hw = L :=
      ⟨_, Projectivization.rep_nonzero L, Projectivization.mk_rep L⟩
    change fwd (inv (b, Projectivization.mk 𝕜 w hw)) = (b, Projectivization.mk 𝕜 w hw)
    rw [hinv b hb w hw, hfwd b hb _ _]
    simp only [LinearEquiv.apply_symm_apply]
  · rw [continuousOn_iff_continuous_domRestrict,
      (hmkq.restrictPreimage_isOpen hS).continuous_iff]
    have hne : ∀ v : mkq ⁻¹' (TotalSpace.proj ⁻¹' e.baseSet),
        e.linearEquivAt 𝕜 v.1.1.proj v.2 v.1.1.2 ≠ 0 :=
      fun v ↦ (LinearEquiv.map_ne_zero_iff _).2 v.1.2
    have hc : Continuous fun v : mkq ⁻¹' (TotalSpace.proj ⁻¹' e.baseSet) ↦
        (v.1.1.proj, Projectivization.mk' 𝕜
          (⟨e.linearEquivAt 𝕜 v.1.1.proj v.2 v.1.1.2, hne v⟩ : {w : F // w ≠ 0})) := by
      refine ((FiberBundle.continuous_proj F E).comp
        (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        (continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _))
      exact continuous_snd.comp (e.continuousOn_toFun.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun v ↦ e.mem_source.2 v.2)
    convert hc using 1
    funext v
    exact hfwd _ v.2 _ v.1.2
  · rw [continuousOn_iff_continuous_domRestrict,
      (hq2.isQuotientMap.restrictPreimage_isOpen hT).continuous_iff]
    have hne : ∀ x : (Prod.map id (Projectivization.mk' 𝕜) :
        B × {v : F // v ≠ 0} → B × ℙ 𝕜 F) ⁻¹' (e.baseSet ×ˢ (univ : Set (ℙ 𝕜 F))),
        (e.linearEquivAt 𝕜 x.1.1 x.2.1).symm x.1.2.1 ≠ 0 :=
      fun x ↦ (LinearEquiv.map_ne_zero_iff _).2 x.1.2.2
    have hsymm : Continuous fun x : (Prod.map id (Projectivization.mk' 𝕜) :
        B × {v : F // v ≠ 0} → B × ℙ 𝕜 F) ⁻¹' (e.baseSet ×ˢ (univ : Set (ℙ 𝕜 F))) ↦
        (⟨x.1.1, e.symm x.1.1 x.1.2.1⟩ : TotalSpace F E) :=
      e.continuousOn_symm.comp_continuous
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
        fun x ↦ ⟨(show x.1.1 ∈ e.baseSet ∧ _ from x.2).1, mem_univ _⟩
    have hc : Continuous fun x : (Prod.map id (Projectivization.mk' 𝕜) :
        B × {v : F // v ≠ 0} → B × ℙ 𝕜 F) ⁻¹' (e.baseSet ×ˢ (univ : Set (ℙ 𝕜 F))) ↦
        mkq ⟨⟨x.1.1, (e.linearEquivAt 𝕜 x.1.1 x.2.1).symm x.1.2.1⟩, hne x⟩ :=
      (continuous_coinduced_rng : Continuous mkq).comp (hsymm.subtype_mk _)
    convert hc using 1
    funext x
    exact hinv _ x.2.1 _ x.1.2.2

end Projective

section Inner

variable {B : Type*} [TopologicalSpace B] (𝕜 : Type*) [RCLike 𝕜] {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (E : B → Type*) [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace 𝕜 (E b)] [TopologicalSpace (TotalSpace F E)]

/-- Degenerate case: `F_0(E)` is a copy of `B`; the projection is a homeomorphism. Catches
Hatcher's topology taken literally as a subspace of `P(E)ᵏ` (for `k = 0` a point, indiscrete).
Catalogue: ht-def-flag-bundle-f-e. -/
theorem flagBundle_zero_homeomorph : Nonempty (TotalSpace
    {L : Fin 0 → ℙ 𝕜 F // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
    (FlagBundle 𝕜 E 0) ≃ₜ B) := by
  have hind : Continuous fun p : TotalSpace
      {L : Fin 0 → ℙ 𝕜 F // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
      (FlagBundle 𝕜 E 0) ↦
      (p.proj, fun i ↦ (⟨p.proj, p.2.1 i⟩ : TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E))) :=
    continuous_induced_dom
  exact ⟨{
    toFun := TotalSpace.proj
    invFun := fun b ↦ ⟨b, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
    left_inv := fun p ↦ by
      rcases p with ⟨b, L, hL⟩
      exact congrArg (TotalSpace.mk b) (Subtype.ext (funext fun i ↦ i.elim0))
    right_inv := fun _ ↦ rfl
    continuous_toFun := hind.fst
    continuous_invFun :=
      continuous_induced_rng.2 (continuous_id.prodMk (continuous_pi fun i ↦ i.elim0)) }⟩

omit [TopologicalSpace B] in
/-- Non-instance: a line bundle has no two orthogonal lines in a fibre, so `F_2(B × 𝕜) = ∅`.
Catches a definition dropping orthogonality, or asking only for distinct lines.
Catalogue: ht-def-flag-bundle-f-e. -/
theorem isEmpty_flagBundle_two_trivial_line :
    IsEmpty (TotalSpace {L : Fin 2 → ℙ 𝕜 𝕜 // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
      (FlagBundle 𝕜 (Trivial B 𝕜) 2)) := by
  refine ⟨fun p ↦ ?_⟩
  rcases p with ⟨b, L, hL⟩
  have htop : ∀ i, (L i).submodule = ⊤ := fun i ↦
    Submodule.eq_top_of_finrank_eq (by rw [(L i).finrank_submodule, Module.finrank_self])
  have h01 : (L 0).submodule ⟂ (L 1).submodule := hL (show (0 : Fin 2) ≠ 1 by decide)
  rw [htop, htop] at h01
  have h1 := h01.inner_eq (Submodule.mem_top (x := (1 : 𝕜))) (Submodule.mem_top (x := (1 : 𝕜)))
  simp at h1

/-- For the trivial bundle `B × V` over a real inner-product space `V`,
`F_k(B × V) ≅ B × F_k(V)` by `(b, L) ↦ (b, L)`; for `V = ℝⁿ` and `k = n` this is
`F(B × ℝⁿ) ≅ B × F(ℝⁿ)`. Catches a topology on `F_k(E)` other than the subspace topology of
`B × P(E)ᵏ` (discrete, or induced by the projection alone).
Catalogue: ht-def-flag-bundle-f-e. -/
theorem flagBundle_trivial_homeomorph (B : Type*) [TopologicalSpace B] (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (k : ℕ) :
    Nonempty (TotalSpace
        {L : Fin k → ℙ ℝ V // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
        (FlagBundle ℝ (Trivial B V) k) ≃ₜ
      B × {L : Fin k → ℙ ℝ V // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}) := by
  have hq : IsQuotientMap (Projectivization.mk' ℝ : {v : V // v ≠ 0} → ℙ ℝ V) :=
    isQuotientMap_quotient_mk'
  have hopen : IsOpenMap (Projectivization.mk' ℝ : {v : V // v ≠ 0} → ℙ ℝ V) := by
    intro U hU
    have hpre : Projectivization.mk' ℝ ⁻¹' (Projectivization.mk' ℝ '' U) = ⋃ a : ℝˣ,
        (fun w : {v : V // v ≠ 0} ↦
          (⟨(a : ℝ) • (w : V), smul_ne_zero a.ne_zero w.2⟩ : {v : V // v ≠ 0})) ⁻¹' U := by
      ext w
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨u, hu, huw⟩
        rw [Projectivization.mk'_eq_mk, Projectivization.mk'_eq_mk,
          Projectivization.mk_eq_mk_iff] at huw
        obtain ⟨a, ha⟩ := huw
        refine ⟨a, ?_⟩
        rwa [show (⟨(a : ℝ) • (w : V), smul_ne_zero a.ne_zero w.2⟩ : {v : V // v ≠ 0}) = u from
          Subtype.ext ha]
      · rintro ⟨a, ha⟩
        refine ⟨_, ha, ?_⟩
        rw [Projectivization.mk'_eq_mk, Projectivization.mk'_eq_mk, Projectivization.mk_eq_mk_iff]
        exact ⟨a, rfl⟩
    rw [← hq.isOpen_preimage, hpre]
    exact isOpen_iUnion fun a ↦ hU.preimage
      ((continuous_const.smul continuous_subtype_val).subtype_mk _)
  have hq2 : IsOpenQuotientMap
      (Prod.map id (Projectivization.mk' ℝ) : B × {v : V // v ≠ 0} → B × ℙ ℝ V) :=
    ⟨Function.surjective_id.prodMap hq.surjective, continuous_id.prodMap hq.continuous,
      IsOpenMap.id.prodMap hopen⟩
  have hΦ : Continuous fun v : {v : TotalSpace V (Trivial B V) // v.2 ≠ 0} ↦
      (⟨v.1.2, v.2⟩ : {w : V // w ≠ 0}) :=
    (continuous_snd.comp ((Trivial.homeomorphProd B V).continuous.comp
      continuous_subtype_val)).subtype_mk _
  have hΨ : Continuous fun x : B × {w : V // w ≠ 0} ↦
      (⟨⟨x.1, x.2.1⟩, x.2.2⟩ : {v : TotalSpace V (Trivial B V) // v.2 ≠ 0}) :=
    ((Trivial.homeomorphProd B V).symm.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hmk : Continuous (ProjectiveBundle.mk : {v : TotalSpace V (Trivial B V) // v.2 ≠ 0} →
      TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ (Trivial B V))) := continuous_coinduced_rng
  have hsnd : Continuous fun p : TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ (Trivial B V)) ↦
      (show ℙ ℝ V from p.2) := by
    refine continuous_coinduced_dom.2 ?_
    exact hq.continuous.comp hΦ
  have hsec : Continuous fun x : B × ℙ ℝ V ↦
      (⟨x.1, x.2⟩ : TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ (Trivial B V))) :=
    hq2.continuous_comp_iff.1 (hmk.comp hΨ)
  have hind : Continuous fun p : TotalSpace
      {L : Fin k → ℙ ℝ V // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
      (FlagBundle ℝ (Trivial B V) k) ↦
      (p.proj, fun i ↦
        (⟨p.proj, p.2.1 i⟩ : TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ (Trivial B V)))) :=
    continuous_induced_dom
  have hL : Continuous fun p : TotalSpace
      {L : Fin k → ℙ ℝ V // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
      (FlagBundle ℝ (Trivial B V) k) ↦ (show Fin k → ℙ ℝ V from p.2.1) := by
    refine continuous_pi fun i ↦ ?_
    exact hsnd.comp ((continuous_apply i).comp hind.snd)
  exact ⟨{
    toFun := fun p ↦ (p.proj, p.2)
    invFun := fun x ↦ ⟨x.1, x.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := hind.fst.prodMk (continuous_induced_rng.2 hL)
    continuous_invFun := continuous_induced_rng.2 (continuous_fst.prodMk (continuous_pi fun i ↦
      hsec.comp (continuous_fst.prodMk
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))))) }⟩

/-- `V_1(E) = S(E)`: `(b, (v)) ↦ (b, v)` is a homeomorphism onto the sphere bundle (the
projection of `E` being continuous). Catches all frames, or orthogonal frames not of unit length,
in place of orthonormal frames.
Catalogue: ht-def-stiefel-bundle-v-e. -/
theorem stiefelBundle_one_homeomorph_sphereBundle
    (hπ : Continuous (TotalSpace.proj : TotalSpace F E → B)) :
    Nonempty (TotalSpace (OrthonormalStiefelManifold 𝕜 F 1) (StiefelBundle 𝕜 E 1) ≃ₜ
      sphereBundle F E) := by
  have hind : Continuous fun p : TotalSpace (OrthonormalStiefelManifold 𝕜 F 1)
      (StiefelBundle 𝕜 E 1) ↦ (p.proj, fun i ↦ (⟨p.proj, p.2.1 i⟩ : TotalSpace F E)) :=
    continuous_induced_dom
  exact ⟨{
    toFun := fun p ↦ ⟨⟨p.proj, p.2.1 0⟩, p.2.2.1 0⟩
    invFun := fun q ↦ ⟨q.1.proj, ⟨fun _ ↦ q.1.2,
      ⟨fun _ ↦ q.2, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩⟩⟩
    left_inv := fun p ↦ by
      rcases p with ⟨b, v, hv⟩
      exact congrArg (TotalSpace.mk b)
        (Subtype.ext (funext fun i ↦ congrArg v (Subsingleton.elim 0 i)))
    right_inv := fun _ ↦ rfl
    continuous_toFun := ((continuous_apply 0).comp hind.snd).subtype_mk _
    continuous_invFun := continuous_induced_rng.2
      ((hπ.comp continuous_subtype_val).prodMk (continuous_pi fun _ ↦ continuous_subtype_val)) }⟩

/-- Degenerate case: `V_0(E)` is a copy of `B`; the projection is a homeomorphism. Catches
Hatcher's topology taken literally as a subspace of `S(E)ᵏ` (for `k = 0` a point, indiscrete).
Catalogue: ht-def-stiefel-bundle-v-e. -/
theorem stiefelBundle_zero_homeomorph :
    Nonempty (TotalSpace (OrthonormalStiefelManifold 𝕜 F 0) (StiefelBundle 𝕜 E 0) ≃ₜ B) := by
  have hind : Continuous fun p : TotalSpace (OrthonormalStiefelManifold 𝕜 F 0)
      (StiefelBundle 𝕜 E 0) ↦ (p.proj, fun i ↦ (⟨p.proj, p.2.1 i⟩ : TotalSpace F E)) :=
    continuous_induced_dom
  exact ⟨{
    toFun := TotalSpace.proj
    invFun := fun b ↦ ⟨b, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
    left_inv := fun p ↦ by
      rcases p with ⟨b, v, hv⟩
      exact congrArg (TotalSpace.mk b) (Subtype.ext (funext fun i ↦ i.elim0))
    right_inv := fun _ ↦ rfl
    continuous_toFun := hind.fst
    continuous_invFun :=
      continuous_induced_rng.2 (continuous_id.prodMk (continuous_pi fun i ↦ i.elim0)) }⟩

omit [TopologicalSpace B] in
/-- Non-instance: a line bundle has no orthonormal `2`-frames, so `V_2(B × 𝕜) = ∅`. Catches a
definition dropping orthogonality (a frame `(v, v)` with `‖v‖ = 1`).
Catalogue: ht-def-stiefel-bundle-v-e. -/
theorem isEmpty_stiefelBundle_two_trivial_line :
    IsEmpty (TotalSpace (OrthonormalStiefelManifold 𝕜 𝕜 2) (StiefelBundle 𝕜 (Trivial B 𝕜) 2)) := by
  refine ⟨fun p ↦ ?_⟩
  rcases p with ⟨b, v, hv⟩
  have h := hv.linearIndependent.fintype_card_le_finrank
  simp at h

/-- Degenerate case: `G_0(E)` is a copy of `B` (each fibre is the one point `{0}`); the projection
is a homeomorphism. Catches a topology on `G_k(E)` other than the quotient topology of `V_k(E)`.
Catalogue: ht-def-grassmann-bundle-g-e. -/
theorem grassmannBundle_zero_homeomorph :
    Nonempty (TotalSpace (Grassmannian 𝕜 F 0) (GrassmannBundle 𝕜 E 0) ≃ₜ B) := by
  have hind : Continuous fun p : TotalSpace (OrthonormalStiefelManifold 𝕜 F 0)
      (StiefelBundle 𝕜 E 0) ↦ (p.proj, fun i ↦ (⟨p.proj, p.2.1 i⟩ : TotalSpace F E)) :=
    continuous_induced_dom
  have hspan : Continuous (GrassmannBundle.span : TotalSpace (OrthonormalStiefelManifold 𝕜 F 0)
      (StiefelBundle 𝕜 E 0) → TotalSpace (Grassmannian 𝕜 F 0) (GrassmannBundle 𝕜 E 0)) :=
    continuous_coinduced_rng
  let z : TotalSpace (Grassmannian 𝕜 F 0) (GrassmannBundle 𝕜 E 0) → B := TotalSpace.proj
  have key : ∀ {b : B} (W : Grassmannian 𝕜 (E b) 0), StiefelManifold.span
      (OrthonormalStiefelManifold.toStiefelManifold (⟨fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0⟩ : OrthonormalStiefelManifold 𝕜 (E b) 0)) = W := fun W ↦ by
    apply Subtype.ext
    exact (by simp [StiefelManifold.span, OrthonormalStiefelManifold.toStiefelManifold] :
      _ = ⊥).trans (Submodule.rank_eq_zero.1 (by simpa using W.2)).symm
  have hz : Continuous z := continuous_coinduced_dom.2 hind.fst
  exact ⟨{
    toFun := z
    invFun := fun b ↦ GrassmannBundle.span
      ⟨b, (⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩ :
        OrthonormalStiefelManifold 𝕜 (E b) 0)⟩
    left_inv := fun p ↦ congrArg (TotalSpace.mk p.proj) (key p.2)
    right_inv := fun _ ↦ rfl
    continuous_toFun := hz
    continuous_invFun := hspan.comp
      (continuous_induced_rng.2 (continuous_id.prodMk (continuous_pi fun i ↦ i.elim0))) }⟩

/-- `G_1(E) = P(E)`: the map `(b, W) ↦ (b, W)` from lines as `1`-dimensional subspaces to
lines as points of `ℙ(E b)` is a continuous bijection over `B`. Catches a topology on `G_k(E)`
finer than the quotient topology of `V_k(E)`, or fibres of the wrong dimension.
Catalogue: ht-def-grassmann-bundle-g-e. -/
theorem grassmannBundle_one_to_projectiveBundle :
    ∃ f : TotalSpace (Grassmannian 𝕜 F 1) (GrassmannBundle 𝕜 E 1) →
        TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E),
      Continuous f ∧ Function.Bijective f ∧ ∀ p, (f p).proj = p.proj := by
  refine ⟨fun p ↦ ⟨p.proj, Projectivization.mk'' p.2.1 (Module.finrank_eq_of_rank_eq p.2.2)⟩,
    ?_, ?_, fun _ ↦ rfl⟩
  · refine continuous_coinduced_dom.2 ?_
    have hind : Continuous fun p : TotalSpace (OrthonormalStiefelManifold 𝕜 F 1)
        (StiefelBundle 𝕜 E 1) ↦ (p.proj, fun i ↦ (⟨p.proj, p.2.1 i⟩ : TotalSpace F E)) :=
      continuous_induced_dom
    have hV : Continuous fun p : TotalSpace (OrthonormalStiefelManifold 𝕜 F 1)
        (StiefelBundle 𝕜 E 1) ↦ (⟨⟨p.proj, p.2.1 0⟩, p.2.2.ne_zero 0⟩ :
          {v : TotalSpace F E // v.2 ≠ 0}) :=
      ((continuous_apply 0).comp hind.snd).subtype_mk _
    have hmk : Continuous (ProjectiveBundle.mk : {v : TotalSpace F E // v.2 ≠ 0} →
        TotalSpace (ℙ 𝕜 F) (ProjectiveBundle 𝕜 E)) := continuous_coinduced_rng
    have key : ∀ {b : B} (v : Fin 1 → E b) (hv : Orthonormal 𝕜 v) h,
        Projectivization.mk'' (Submodule.span 𝕜 (range v)) h =
          Projectivization.mk 𝕜 (v 0) (hv.ne_zero 0) := fun v hv h ↦ by
      apply Projectivization.submodule_injective
      rw [Projectivization.submodule_mk'', Projectivization.submodule_mk, range_unique]
      rfl
    convert hmk.comp hV using 1
    funext p
    exact congrArg (TotalSpace.mk p.proj) (key _ p.2.2 _)
  · have hrank : ∀ {b : B} (L : ℙ 𝕜 (E b)),
        Module.rank 𝕜 L.submodule = ((1 : ℕ) : Cardinal) := fun L ↦ by
      rw [← Module.finrank_eq_rank, L.finrank_submodule]
    refine Function.bijective_iff_has_inverse.2
      ⟨fun q ↦ ⟨q.proj, ⟨Projectivization.submodule q.2, hrank q.2⟩⟩, fun p ↦ ?_, fun q ↦ ?_⟩
    · rcases p with ⟨b, W, hW⟩
      exact congrArg (TotalSpace.mk b) (Subtype.ext (Projectivization.submodule_mk'' _ _))
    · rcases q with ⟨b, L⟩
      exact congrArg (TotalSpace.mk b) (Projectivization.mk''_submodule L)

omit [TopologicalSpace B] in
/-- Non-instance: a line bundle has no `2`-dimensional subspaces in a fibre, so
`G_2(B × 𝕜) = ∅`. Catches a fibre of subspaces of dimension at most `k`, or of codimension `k`.
Catalogue: ht-def-grassmann-bundle-g-e. -/
theorem isEmpty_grassmannBundle_two_trivial_line :
    IsEmpty (TotalSpace (Grassmannian 𝕜 𝕜 2) (GrassmannBundle 𝕜 (Trivial B 𝕜) 2)) := by
  refine ⟨fun p ↦ ?_⟩
  rcases p with ⟨b, W, hW⟩
  have h := Submodule.finrank_le W
  rw [Module.finrank_eq_of_rank_eq hW, Module.finrank_self] at h
  omega

end Inner

section Concrete

/-- The zero vector of `Unit × ℝ` is not a unit vector, so it is not in `S(E)`. Catches
the closed disk `‖v‖ ≤ 1` (or the open disk) in place of the sphere.
Catalogue: ht-def-sphere-bundle. -/
theorem zero_notMem_sphereBundle_trivial :
    (⟨(), 0⟩ : TotalSpace ℝ (Trivial Unit ℝ)) ∉ sphereBundle ℝ (Trivial Unit ℝ) := by
  simp [sphereBundle]

/-- The unit vector `1` of `Unit × ℝ` lies in `D(E)`: the disks are closed. Catches the
open disk `‖v‖ < 1`.
Catalogue: ht-def-disk-bundle-d-e. -/
theorem one_mem_unitDiskBundle_trivial :
    (⟨(), 1⟩ : TotalSpace ℝ (Trivial Unit ℝ)) ∈ unitDiskBundle ℝ (Trivial Unit ℝ) := by
  simp [unitDiskBundle]

/-- `P(ℝ × ℝ) ≅ ℝ × ℙ(ℝ)`, the trivial line bundle over `ℝ`. Catches the discrete
topology on `P(E)` (which would make `ℝ` discrete).
Catalogue: ht-def-projective-bundle-p-e. -/
theorem projectiveBundle_trivial_real_homeomorph :
    Nonempty (TotalSpace (ℙ ℝ ℝ) (ProjectiveBundle ℝ (Trivial ℝ ℝ)) ≃ₜ ℝ × ℙ ℝ ℝ) :=
  projectiveBundle_trivial_homeomorph ℝ ℝ

/-- Test (the unit scalars over `ℂ` are the circle `S¹`): in `P_ℂ(Unit × ℂ)` the unit vectors
`1` and `i` span the same complex line, `i = i • 1` with `|i| = 1`. Catches complex lines taken
modulo the real unit scalars `±1` only.
Catalogue: ht-def-projective-bundle-p-e. -/
theorem projectiveBundle_mk_one_eq_mk_I_complex :
    (ProjectiveBundle.mk (K := ℂ) ⟨⟨(), (1 : ℂ)⟩, one_ne_zero⟩ :
        TotalSpace (ℙ ℂ ℂ) (ProjectiveBundle ℂ (Trivial Unit ℂ))) =
      ProjectiveBundle.mk ⟨⟨(), Complex.I⟩, Complex.I_ne_zero⟩ := by
  have h : (Projectivization.mk ℂ (1 : ℂ) one_ne_zero : ℙ ℂ ℂ) =
      Projectivization.mk ℂ Complex.I Complex.I_ne_zero :=
    (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      ⟨-Complex.I, by simp only [smul_eq_mul, neg_mul, Complex.I_mul_I, neg_neg]⟩
  exact congrArg (TotalSpace.mk (E := ProjectiveBundle ℂ (Trivial Unit ℂ)) ()) h

/-- Test (the unit scalars over `ℝ` are `±1`): in `P_ℝ(Unit × ℂ)`, `ℂ` a real plane, the unit
vectors `1` and `i` span different real lines. Catches real lines taken modulo the circle.
Catalogue: ht-def-projective-bundle-p-e. -/
theorem projectiveBundle_mk_one_ne_mk_I_real :
    (ProjectiveBundle.mk (K := ℝ) ⟨⟨(), (1 : ℂ)⟩, one_ne_zero⟩ :
        TotalSpace (ℙ ℝ ℂ) (ProjectiveBundle ℝ (Trivial Unit ℂ))) ≠
      ProjectiveBundle.mk ⟨⟨(), Complex.I⟩, Complex.I_ne_zero⟩ := by
  intro h
  have h' : (Projectivization.mk ℝ (1 : ℂ) one_ne_zero : ℙ ℝ ℂ) =
      Projectivization.mk ℝ Complex.I Complex.I_ne_zero :=
    (TotalSpace.mk_inj (E := ProjectiveBundle ℝ (Trivial Unit ℂ)) (b := ())).1 h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h'
  have := congrArg Complex.re ha
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.one_re, zero_ne_one] at this

/-- Test inside the printed domain: for the trivial real plane bundle `ℝ × ℝ²`, the topology of
`P(E)` is the quotient topology of `S(E) = ℝ × S¹` under `v ↦ [v]` (Hatcher's `U × RP¹`).
Catches a topology on `P(E)` other than the quotient one.
Catalogue: ht-def-projective-bundle-p-e. -/
theorem projectiveBundle_topologicalSpace_eq_sphereBundle_trivial_plane :
    (ProjectiveBundle.TotalSpace.topologicalSpace :
        TopologicalSpace (TotalSpace (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))
          (ProjectiveBundle ℝ (Trivial ℝ (EuclideanSpace ℝ (Fin 2)))))) =
      TopologicalSpace.coinduced (fun v : sphereBundle (EuclideanSpace ℝ (Fin 2))
          (Trivial ℝ (EuclideanSpace ℝ (Fin 2))) ↦
        (ProjectiveBundle.mk (K := ℝ) ⟨v.1, Bundle.ne_zero_of_mem_sphereBundle v.2⟩ :
          TotalSpace (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))
            (ProjectiveBundle ℝ (Trivial ℝ (EuclideanSpace ℝ (Fin 2)))))) inferInstance :=
  Bundle.projectiveBundle_topologicalSpace_eq_coinduced_sphereBundle_of_riemannian _

/-- Example at the edge of the printed domain (rank `1`, where `RPⁿ⁻¹` is a point): for the trivial
line bundle `ℝ × ℝ`, the topology of `P(E)` is the quotient topology of `S(E) = ℝ × {±1}` by `±1`.
Catches a topology on `P(E)` other than the quotient one.
Catalogue: ht-def-projective-bundle-p-e. -/
theorem projectiveBundle_topologicalSpace_eq_sphereBundle_trivial_line :
    (ProjectiveBundle.TotalSpace.topologicalSpace :
        TopologicalSpace (TotalSpace (ℙ ℝ ℝ) (ProjectiveBundle ℝ (Trivial ℝ ℝ)))) =
      TopologicalSpace.coinduced (fun v : sphereBundle ℝ (Trivial ℝ ℝ) ↦
        (ProjectiveBundle.mk (K := ℝ) ⟨v.1, Bundle.ne_zero_of_mem_sphereBundle v.2⟩ :
          TotalSpace (ℙ ℝ ℝ) (ProjectiveBundle ℝ (Trivial ℝ ℝ)))) inferInstance :=
  Bundle.projectiveBundle_topologicalSpace_eq_coinduced_sphereBundle_of_riemannian _

/-- Test inside the printed domain: for the trivial real plane bundle `ℝ × ℝ²`, `P(E) → ℝ` is a
fibre bundle with fibre `ℙ(ℝ²) = RP¹`. Catches a topology on `P(E)` that is not locally a product.
Catalogue: ht-def-projective-bundle-p-e. -/
theorem isFiberBundle_projectiveBundle_trivial_plane :
    IsFiberBundle (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))
      (TotalSpace.proj : TotalSpace (ℙ ℝ (EuclideanSpace ℝ (Fin 2)))
        (ProjectiveBundle ℝ (Trivial ℝ (EuclideanSpace ℝ (Fin 2)))) → ℝ) :=
  Bundle.isFiberBundle_projectiveBundle ℝ _

/-- At the edge of the printed domain (rank `1`, where `RPⁿ⁻¹` is a point): for the trivial
complex line bundle `ℝ × ℂ` over `ℂ`, `P(E) → ℝ` is a fibre bundle with fibre the point `ℙ_ℂ(ℂ)`.
Catches a topology on `P(E)` that is not locally a product.
Catalogue: ht-def-projective-bundle-p-e. -/
theorem isFiberBundle_projectiveBundle_trivial_complex_line :
    IsFiberBundle (ℙ ℂ ℂ)
      (TotalSpace.proj : TotalSpace (ℙ ℂ ℂ) (ProjectiveBundle ℂ (Trivial ℝ ℂ)) → ℝ) :=
  Bundle.isFiberBundle_projectiveBundle ℂ _

/-- Non-instance: `ℂ` is a real plane, so it has no three pairwise orthogonal real lines and
`F_3(Unit × ℂ) = ∅`. Catches pairwise distinct lines in place of pairwise orthogonal lines
(`[1], [i], [1 + i]` are distinct).
Catalogue: ht-def-flag-bundle-f-e. -/
theorem isEmpty_flagBundle_three_complex :
    IsEmpty (TotalSpace
      {L : Fin 3 → ℙ ℝ ℂ // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
      (FlagBundle ℝ (Trivial Unit ℂ) 3)) := by
  refine ⟨fun p ↦ ?_⟩
  rcases p with ⟨b, L, hL⟩
  have hmem : ∀ i, (L i).rep ∈ (L i).submodule := fun i ↦ by
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self _
  have hli : LinearIndependent ℝ fun i ↦ (L i).rep :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (fun i ↦ (L i).rep_nonzero)
      fun i j hij ↦ (hL hij).inner_eq (hmem i) (hmem j)
  have h := hli.fintype_card_le_finrank
  change 3 ≤ Module.finrank ℝ ℂ at h
  rw [Complex.finrank_real_complex] at h
  omega

/-- Degenerate case: `F_0(ℝ × ℝ) ≅ ℝ`. Catches Hatcher's subspace of `P(E)ᵏ` taken literally
(for `k = 0` indiscrete, not homeomorphic to `ℝ`).
Catalogue: ht-def-flag-bundle-f-e. -/
theorem flagBundle_zero_real_homeomorph :
    Nonempty (TotalSpace
      {L : Fin 0 → ℙ ℝ ℝ // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
      (FlagBundle ℝ (Trivial ℝ ℝ) 0) ≃ₜ ℝ) :=
  flagBundle_zero_homeomorph ℝ (Trivial ℝ ℝ)

/-- In `F_1(Unit × ℂ) = ℙ_ℝ(ℂ)`, the lines other than the real axis `[1]` form an open
set (its preimage in `ℂ ∖ 0` is `Im z ≠ 0`). Catches the topology induced by the projection
alone (over a point, indiscrete).
Catalogue: ht-def-flag-bundle-f-e. -/
theorem isOpen_flagBundle_one_ne_line :
    IsOpen {p : TotalSpace
      {L : Fin 1 → ℙ ℝ ℂ // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
      (FlagBundle ℝ (Trivial Unit ℂ) 1) | p.2.1 0 ≠ Projectivization.mk ℝ (1 : ℂ) one_ne_zero} := by
  have hT : IsOpen {q : TotalSpace (ℙ ℝ ℂ) (ProjectiveBundle ℝ (Trivial Unit ℂ)) |
      q.2 ≠ Projectivization.mk ℝ (1 : ℂ) one_ne_zero} := by
    rw [isOpen_coinduced]
    have hc : Continuous fun v : {v : TotalSpace ℂ (Trivial Unit ℂ) // v.2 ≠ 0} ↦ (v.1.2 : ℂ) :=
      continuous_snd.comp ((Trivial.homeomorphProd Unit ℂ).continuous.comp continuous_subtype_val)
    convert (isOpen_compl_singleton (x := (0 : ℝ))).preimage (Complex.continuous_im.comp hc)
      using 1
    ext v
    simp only [mem_preimage, mem_ofPred_eq, Function.comp_apply, mem_compl_iff,
      mem_singleton_iff]
    change Projectivization.mk ℝ v.1.2 v.2 ≠ _ ↔ _
    rw [Ne, Projectivization.mk_eq_mk_iff]
    constructor
    · intro h him
      refine h ⟨Units.mk0 (v.1.2 : ℂ).re fun hre ↦ v.2 (Complex.ext hre him), ?_⟩
      apply Complex.ext <;> simp [Units.smul_def, him]
    · rintro him ⟨a, ha⟩
      apply him
      rw [← ha]
      simp [Units.smul_def]
  have hind : Continuous fun p : TotalSpace
      {L : Fin 1 → ℙ ℝ ℂ // Pairwise fun i j ↦ (L i).submodule ⟂ (L j).submodule}
      (FlagBundle ℝ (Trivial Unit ℂ) 1) ↦ (p.proj, fun i ↦
        (⟨p.proj, p.2.1 i⟩ : TotalSpace (ℙ ℝ ℂ) (ProjectiveBundle ℝ (Trivial Unit ℂ)))) :=
    continuous_induced_dom
  exact hT.preimage ((continuous_apply 0).comp hind.snd)

/-- Degenerate case: `V_0(ℝ × ℝ) ≅ ℝ`. Catches Hatcher's subspace of `S(E)ᵏ` taken literally
(for `k = 0` indiscrete, not homeomorphic to `ℝ`).
Catalogue: ht-def-stiefel-bundle-v-e. -/
theorem stiefelBundle_zero_real_homeomorph :
    Nonempty (TotalSpace (OrthonormalStiefelManifold ℝ ℝ 0) (StiefelBundle ℝ (Trivial ℝ ℝ) 0) ≃ₜ
      ℝ) :=
  stiefelBundle_zero_homeomorph ℝ (Trivial ℝ ℝ)

/-- Degenerate case: `G_0(ℝ × ℝ) ≅ ℝ`. Catches the discrete topology on `G_k(E)` (which would
make `ℝ` discrete).
Catalogue: ht-def-grassmann-bundle-g-e. -/
theorem grassmannBundle_zero_real_homeomorph :
    Nonempty (TotalSpace (Grassmannian ℝ ℝ 0) (GrassmannBundle ℝ (Trivial ℝ ℝ) 0) ≃ₜ ℝ) :=
  grassmannBundle_zero_homeomorph ℝ (Trivial ℝ ℝ)

/-- The disk bundle of `Unit × ℝ` is closed in the total space: it is the set where the
continuous fibre norm `p ↦ ‖p.2‖` is at most `1`. Catches the open disk `‖v‖ < 1`, whose closure
adds the unit vectors `±1`.
Catalogue: ht-def-disk-bundle-d-e. -/
theorem isClosed_unitDiskBundle_trivial : IsClosed (unitDiskBundle ℝ (Trivial Unit ℝ)) := by
  have hc : Continuous fun p : TotalSpace ℝ (Trivial Unit ℝ) ↦ (p.2 : ℝ) :=
    continuous_snd.comp (Trivial.homeomorphProd Unit ℝ).continuous
  change IsClosed {p : TotalSpace ℝ (Trivial Unit ℝ) | ‖(p.2 : ℝ)‖ ≤ 1}
  exact isClosed_le (continuous_norm.comp hc) continuous_const

end Concrete

end Bundle
