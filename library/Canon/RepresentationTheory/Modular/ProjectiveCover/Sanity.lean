import Canon.RepresentationTheory.Modular.ProjectiveCover
import Canon.RepresentationTheory.FiniteGroup.SplittingField
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Noetherian.Basic

universe v u w

open CategoryTheory Limits MonoidalCategory

namespace ProjectiveCoverSanity

/-- `ℤ/2` is not a projective `ℤ`-module: `2 • 1 = 0`, while a projective module embeds in a free
module, which has no `2`-torsion. -/
theorem zmod_two_not_projective : ¬ Module.Projective ℤ (ZMod 2) := by
  rintro ⟨s, hs⟩
  have h2 : (2 : ℤ) • s 1 = 0 := by
    rw [← map_zsmul, show (2 : ℤ) • (1 : ZMod 2) = 0 by decide, map_zero]
  rcases smul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact (by decide : (1 : ZMod 2) ≠ 0) (hs.injective (h.trans (map_zero s).symm))

/-- A field is an indecomposable projective module over itself. -/
theorem isIndecomposableProjective_field (k : Type u) [Field k] :
    Module.IsIndecomposableProjective k k :=
  ⟨indecomposable_of_simple _, inferInstance⟩

/-- The zero module is not an indecomposable projective module. -/
theorem not_isIndecomposableProjective_punit (k : Type u) [Field k] :
    ¬ Module.IsIndecomposableProjective k PUnit.{v + 1} :=
  fun h => h.1.1 (ModuleCat.isZero_of_subsingleton _)

/-- `k × k = k ⊕ k` is projective but decomposable. -/
theorem not_isIndecomposableProjective_prod (k : Type u) [Field k] :
    ¬ Module.IsIndecomposableProjective k (k × k) := by
  rintro ⟨⟨-, h⟩, -⟩
  have hk : ¬ IsZero (ModuleCat.of k k) := fun hz =>
    not_subsingleton k (ModuleCat.subsingleton_of_isZero hz)
  rcases h _ _ (ModuleCat.biprodIsoProd (ModuleCat.of k k) (ModuleCat.of k k)).symm with h | h <;>
    exact hk h

/-- `ℤ/2` is an indecomposable `ℤ`-module but is not projective, so it is not a PIM. -/
theorem not_isIndecomposableProjective_zmod_two :
    ¬ Module.IsIndecomposableProjective ℤ (ZMod 2) :=
  fun h => zmod_two_not_projective h.2

/-- The identity is an essential epimorphism. -/
theorem isEssentialEpi_id (k : Type u) [Field k] (M : Type v) [AddCommGroup M] [Module k M] :
    (LinearMap.id : M →ₗ[k] M).IsEssentialEpi :=
  ⟨fun x => ⟨x, rfl⟩, fun U h => by rwa [Submodule.map_id] at h⟩

/-- The zero map `M → 0` is an essential epimorphism exactly when `M = 0`. -/
theorem isEssentialEpi_zero_iff (k : Type u) [Field k] (M : Type v) [AddCommGroup M]
    [Module k M] : (0 : M →ₗ[k] PUnit.{w + 1}).IsEssentialEpi ↔ Subsingleton M := by
  constructor
  · rintro ⟨-, h⟩
    have hb := h ⊥ (eq_top_iff.mpr fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _)
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ (⊥ : Submodule k M) := hb ▸ Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule k M) := hb ▸ Submodule.mem_top
    rw [(Submodule.mem_bot k).mp hx, (Submodule.mem_bot k).mp hy]
  · intro _
    exact ⟨fun y => ⟨0, Subsingleton.elim _ _⟩,
      fun U _ => eq_top_iff.mpr fun x _ => by rw [Subsingleton.elim x 0]; exact U.zero_mem⟩

/-- The projection `k × k → k` is not essential: `k × 0` already maps onto `k`. -/
theorem not_isEssentialEpi_fst (k : Type u) [Field k] :
    ¬ (LinearMap.fst k k k).IsEssentialEpi := by
  rintro ⟨-, h⟩
  have h1 : (LinearMap.range (LinearMap.inl k k k)).map (LinearMap.fst k k k) = ⊤ :=
    eq_top_iff.mpr fun x _ => Submodule.mem_map.mpr ⟨_, LinearMap.mem_range_self _ x, rfl⟩
  have h2 : ((0 : k), (1 : k)) ∈ LinearMap.range (LinearMap.inl k k k) :=
    (h _ h1) ▸ Submodule.mem_top
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp h2
  have := congrArg Prod.snd hy
  simp at this

/-- The zero endomorphism of `k` is not an essential epimorphism (it is not surjective, although
no submodule maps onto its image `0 ≠ k`). -/
theorem not_isEssentialEpi_zero (k : Type u) [Field k] :
    ¬ (0 : k →ₗ[k] k).IsEssentialEpi := by
  rintro ⟨h, -⟩
  obtain ⟨x, hx⟩ := h 1
  simp at hx

section Cover

variable {C : Type u} [Category.{v} C]

/-- An isomorphism out of a projective object is a projective cover. -/
theorem isProjectiveCover_of_isIso {P M : C} (f : P ⟶ M) (hP : Projective P) (_ : IsIso f) :
    IsProjectiveCover f :=
  ⟨hP, inferInstance, fun _ g _ => by
    rw [show g = (g ≫ f) ≫ inv f by simp]; infer_instance⟩

/-- If `U` is projective, the identity `U → U` is a projective cover of `U`. -/
theorem isProjectiveCover_id {U : C} (hU : Projective U) : IsProjectiveCover (𝟙 U) :=
  isProjectiveCover_of_isIso _ hU inferInstance

/-- Any morphism between zero objects is a projective cover. -/
theorem isProjectiveCover_of_isZero [HasZeroMorphisms C] {P M : C} (f : P ⟶ M) (hP : IsZero P)
    (hM : IsZero M) : IsProjectiveCover f :=
  ⟨hP.projective, ⟨fun g h _ => hM.eq_of_src g h⟩, fun _ _ _ => ⟨fun a b _ => hP.eq_of_src a b⟩⟩

/-- A projective cover of a projective object is an isomorphism. -/
theorem isIso_of_isProjectiveCover [Abelian C] {P M : C} {f : P ⟶ M} (hf : IsProjectiveCover f)
    (hM : Projective M) : IsIso f := by
  obtain ⟨-, hepi, hess⟩ := hf
  let s := Projective.factorThru (𝟙 M) f
  have hs : s ≫ f = 𝟙 M := Projective.factorThru_comp (𝟙 M) f
  have : Epi s := hess s (by rw [hs]; infer_instance)
  have : Mono s := mono_of_mono_fac hs
  have : IsIso s := isIso_of_mono_of_epi s
  have hf' : f = inv s := by rw [← cancel_epi s, hs, IsIso.hom_inv_id]
  rw [hf']; infer_instance

end Cover

/-- The projection `k × k → k` is not a projective cover in `ModuleCat k`: `k → k × k`,
`x ↦ (x, 0)`, composes to an epimorphism without being one. -/
theorem not_isProjectiveCover_fst (k : Type u) [Field k] :
    ¬ IsProjectiveCover (ModuleCat.ofHom (LinearMap.fst k k k)) := by
  rintro ⟨-, -, h⟩
  have hg := h (ModuleCat.ofHom (LinearMap.inl k k k)) (by
    rw [ModuleCat.epi_iff_surjective]; intro x; exact ⟨x, rfl⟩)
  rw [ModuleCat.epi_iff_surjective] at hg
  obtain ⟨y, hy⟩ := hg ((0, 1) : k × k)
  have := congrArg Prod.snd hy
  simp at this

/-- The identity of `ℤ/2` is an essential epimorphism but not a projective cover over `ℤ`. -/
theorem not_isProjectiveCover_id_zmod_two :
    ¬ IsProjectiveCover (𝟙 (ModuleCat.of ℤ (ZMod 2))) :=
  fun h => zmod_two_not_projective ((IsProjective.iff_projective (ZMod 2)).mpr h.1)

/-- Agreement with the module-level definition `Module.IsProjectiveCover` of
`Canon.RepresentationTheory.FiniteGroup.SplittingField` (nodes rt-def-projective-cover and
rt-con-projective-cover: `P` projective, `π` surjective, `ker π` superfluous): in `ModuleCat R`,
`ModuleCat.ofHom π` is a projective cover exactly when `π` is one in that sense. -/
theorem isProjectiveCover_ofHom_iff (R : Type u) [Ring R] {P M : Type u} [AddCommGroup P]
    [Module R P] [AddCommGroup M] [Module R M] (π : P →ₗ[R] M) :
    IsProjectiveCover (ModuleCat.ofHom π) ↔ Module.IsProjectiveCover π := by
  unfold IsProjectiveCover Module.IsProjectiveCover
  rw [IsProjective.iff_projective, ModuleCat.epi_iff_surjective]
  constructor
  · rintro ⟨hP, hs, h⟩
    refine ⟨hP, hs, fun U hU => ?_⟩
    have he := h (ModuleCat.ofHom U.subtype) (by
      rw [ModuleCat.epi_iff_surjective]
      intro m
      obtain ⟨p, rfl⟩ := hs m
      obtain ⟨u, hu, k, hk, rfl⟩ := Submodule.mem_sup.mp (hU ▸ Submodule.mem_top : p ∈ U ⊔ π.ker)
      refine ⟨⟨u, hu⟩, ?_⟩
      change π u = (ModuleCat.ofHom π).hom (u + k)
      rw [LinearMap.mem_ker] at hk
      simp [hk])
    rw [ModuleCat.epi_iff_surjective, ← LinearMap.range_eq_top] at he
    simpa using he
  · rintro ⟨hP, hs, h⟩
    refine ⟨hP, hs, fun Q g hg => ?_⟩
    rw [ModuleCat.epi_iff_surjective] at hg ⊢
    rw [← LinearMap.range_eq_top]
    apply h
    rw [← Submodule.comap_map_eq, ← LinearMap.range_comp]
    have : LinearMap.range (π ∘ₗ g.hom) = ⊤ := LinearMap.range_eq_top.mpr hg
    change Submodule.comap π (LinearMap.range (π ∘ₗ g.hom)) = ⊤
    rw [this, Submodule.comap_top]

section Heller

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- `Ω M = 0` if and only if `M` is projective. -/
theorem isZero_heller_iff {M : C} (c : ProjectiveCover M) : IsZero c.heller ↔ Projective M := by
  constructor
  · intro h
    have : Mono c.π := Preadditive.mono_of_isZero_kernel c.π h
    have : Epi c.π := c.isProjectiveCover.2.1
    have : IsIso c.π := isIso_of_mono_of_epi c.π
    exact Projective.of_iso (asIso c.π) c.isProjectiveCover.1
  · intro hM
    have := isIso_of_isProjectiveCover c.isProjectiveCover hM
    exact isZero_kernel_of_mono c.π

omit [Abelian C] in
/-- The identity of `op N` is an injective hull of `N` (a projective cover in `Cᵒᵖ`) only when
`N` is injective: the hull constraint of `hellerPow` excludes `ι = 𝟙` for every other `N`. -/
theorem isProjectiveCover_op_id_iff (N : C) :
    IsProjectiveCover (𝟙 (Opposite.op N)) ↔ Injective N :=
  ⟨fun h => Injective.injective_iff_projective_op.mpr h.1,
    fun _ => isProjectiveCover_id inferInstance⟩

variable (S : ObjectProperty C) (cov : ∀ M : S.FullSubcategory, ProjectiveCover M.obj)
  (hull : ∀ N : S.FullSubcategory, ProjectiveCover (Opposite.op N.obj))
  (hΩ : ∀ M, S (cov M).heller) (hΩinv : ∀ N, S (cokernel (hull N).π.unop))

/-- `Ω¹ M = 0` if and only if `M` is projective: positive powers are syzygies. -/
theorem isZero_hellerPow_one_iff (M : S.FullSubcategory) :
    IsZero (hellerPow S cov hull hΩ hΩinv 1 M).obj ↔ Projective M.obj :=
  isZero_heller_iff (cov M)

/-- `Ω⁻¹ N = 0` if and only if `N` is injective: negative powers are cokernels of injective
hulls (dual to `Ω M = 0 ↔ M` projective). -/
theorem isZero_hellerPow_neg_one_iff (N : S.FullSubcategory) :
    IsZero (hellerPow S cov hull hΩ hΩinv (-1) N).obj ↔ Injective N.obj := by
  change IsZero (cokernel (hull N).π.unop) ↔ _
  have hc := (hull N).isProjectiveCover
  have : Projective (hull N).P := hc.1
  have : Epi (hull N).π := hc.2.1
  constructor
  · intro h
    have : Epi (hull N).π.unop := Preadditive.epi_of_isZero_cokernel _ h
    have : IsIso (hull N).π.unop := isIso_of_mono_of_epi _
    exact Injective.of_iso (asIso (hull N).π.unop).symm inferInstance
  · intro hN
    have : IsIso (hull N).π :=
      isIso_of_isProjectiveCover hc (Injective.injective_iff_projective_op.mp hN)
    exact isZero_cokernel_of_epi _

/-- The resolution of a projective `Z` by itself in degree `0` is minimal. -/
theorem isMinimal_self (Z : C) [Projective Z] : (ProjectiveResolution.self Z).IsMinimal := by
  have h0 : ∀ n : ℕ, IsZero ((ProjectiveResolution.self Z).complex.X (n + 1)) := fun n => by
    apply HomologicalComplex.isZero_single_obj_X; simp
  have hiso : IsIso ((ProjectiveResolution.self Z).π.f 0) := by
    simp only [ProjectiveResolution.self_π, HomologicalComplex.id_f]
    exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
  refine ⟨isProjectiveCover_of_isIso _ ((ProjectiveResolution.self Z).projective 0) hiso,
    isProjectiveCover_of_isZero _ (h0 0) (isZero_kernel_of_mono _), fun n => ?_⟩
  exact isProjectiveCover_of_isZero _ (h0 (n + 1)) ((h0 n).of_mono (kernel.ι _))

/-- In a minimal resolution of a projective object, `P₀ → Z` is an isomorphism. -/
theorem isIso_π_of_isMinimal {Z : C} (P : ProjectiveResolution Z) (hP : P.IsMinimal)
    (hZ : Projective Z) : IsIso (P.π.f 0) :=
  isIso_of_isProjectiveCover hP.1 hZ

end Heller

/-- The relative injective hull sends `n` to `p ↦ (π p)(n)`: the dual of `π` after `N → N**`. -/
theorem relativeInjectiveHull_apply {R : Type u} [CommRing R] {G : Type u} [Group G]
    {N : Rep.{u} R G} (c : ProjectiveCover ((ihom N).obj (𝟙_ (Rep.{u} R G)))) (n : N.V)
    (p : c.P.V) :
    (show c.P.V →ₗ[R] (𝟙_ (Rep.{u} R G)).V from (Rep.relativeInjectiveHull c).hom n) p =
      (show N.V →ₗ[R] (𝟙_ (Rep.{u} R G)).V from c.π.hom p) n :=
  rfl

/-- For the identity cover of a projective `N*`, the relative injective hull is the double-dual
map `n ↦ (φ ↦ φ n)`. -/
theorem relativeInjectiveHull_id_apply {R : Type u} [CommRing R] {G : Type u} [Group G]
    {N : Rep.{u} R G} (h : IsProjectiveCover (𝟙 ((ihom N).obj (𝟙_ (Rep.{u} R G))))) (n : N.V)
    (φ : N.V →ₗ[R] (𝟙_ (Rep.{u} R G)).V) :
    (show (N.V →ₗ[R] (𝟙_ (Rep.{u} R G)).V) →ₗ[R] (𝟙_ (Rep.{u} R G)).V from
      (Rep.relativeInjectiveHull ⟨_, _, h⟩).hom n) φ = φ n :=
  rfl

/-- For `N` projective over `R` (for instance free of finite rank, or an `RG`-lattice over a
DVR), the relative injective hull `N → I_N` is injective. -/
theorem relativeInjectiveHull_injective {R : Type u} [CommRing R] {G : Type v} [Group G]
    {N : Rep.{u} R G} [Module.Projective R N.V]
    (c : ProjectiveCover ((ihom N).obj (𝟙_ (Rep.{u} R G)))) :
    Function.Injective (Rep.relativeInjectiveHull c).hom := by
  intro x y hxy
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff R (x - y)]
  intro φ
  obtain ⟨p, hp⟩ := (Rep.epi_iff_surjective c.π).mp c.isProjectiveCover.2.1
    (show ((ihom N).obj (𝟙_ (Rep.{u} R G))).V from φ)
  have h : (show N.V →ₗ[R] (𝟙_ (Rep.{u} R G)).V from c.π.hom p) x =
      (show N.V →ₗ[R] (𝟙_ (Rep.{u} R G)).V from c.π.hom p) y :=
    congrArg (fun z => (show c.P.V →ₗ[R] (𝟙_ (Rep.{u} R G)).V from z) p) hxy
  rw [hp] at h
  rw [map_sub, sub_eq_zero]
  exact h

/-- If `N` has no nonzero linear forms (`N* = 0`), the relative injective hull is zero. -/
theorem relativeInjectiveHull_apply_eq_zero {R : Type u} [CommRing R] {G : Type u} [Group G]
    {N : Rep.{u} R G} (c : ProjectiveCover ((ihom N).obj (𝟙_ (Rep.{u} R G))))
    (h : ∀ (f : N.V →ₗ[R] (𝟙_ (Rep.{u} R G)).V) (n : N.V), f n = 0) (n : N.V) :
    (Rep.relativeInjectiveHull c).hom n = 0 :=
  LinearMap.ext fun p => h (show N.V →ₗ[R] (𝟙_ (Rep.{u} R G)).V from c.π.hom p) n

/-- `ℤ/2` with the trivial action of the trivial group, a `ℤ`-module that is not a lattice. -/
abbrev zmodTwoRep : Rep.{0} ℤ Unit := Rep.trivial ℤ Unit (ZMod 2)

/-- Non-instance: for `N = ℤ/2` over `ℤ`, `N* = Hom_ℤ(ℤ/2, ℤ) = 0`, so the relative injective hull
is zero on `N ≠ 0` and not injective: the lattice hypothesis is needed. -/
theorem not_injective_relativeInjectiveHull_zmodTwo
    (c : ProjectiveCover ((ihom zmodTwoRep).obj (𝟙_ (Rep.{0} ℤ Unit)))) :
    ¬ Function.Injective (Rep.relativeInjectiveHull c).hom := by
  intro h
  have h0 := relativeInjectiveHull_apply_eq_zero c (fun f n => by
    have h2 : (2 : ℤ) • f n = 0 := by
      rw [← map_smul]
      have : (2 : ℤ) • n = 0 := by
        rw [two_smul]; exact CharTwo.add_self_eq_zero n
      rw [this, map_zero]
    change (2 : ℤ) • (f n : ℤ) = 0 at h2
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num))
  exact absurd (h ((h0 1).trans (h0 0).symm)) (by decide)

section HellerLattice

variable {R : Type u} [CommRing R] {G : Type v} [Group G] (S : ObjectProperty (Rep.{u} R G))
  (cov : ∀ M : S.FullSubcategory, ProjectiveCover M.obj)
  (covDual : ∀ N : S.FullSubcategory, ProjectiveCover ((ihom N.obj).obj (𝟙_ (Rep.{u} R G))))
  (hΩ : ∀ M, S (cov M).heller)
  (hΩinv : ∀ N, S (cokernel (Rep.relativeInjectiveHull (covDual N))))

/-- `Ω¹ M = 0` in the lattice case if and only if `M` is projective (through
`Rep.hellerPowLattice`): its positive branch is one syzygy (not `M` itself, not two steps). -/
theorem isZero_hellerPowLattice_one_iff (M : S.FullSubcategory) :
    IsZero (Rep.hellerPowLattice S cov covDual hΩ hΩinv 1 M).obj ↔ Projective M.obj :=
  isZero_heller_iff (cov M)

/-- `Ω⁻¹ N = 0` in the lattice case if and only if the relative injective hull `N → I_N` is an
epimorphism: `Ω⁻¹` is one cokernel of the relative hull (not `N` itself, not two steps). -/
theorem isZero_hellerPowLattice_neg_one_iff (N : S.FullSubcategory) :
    IsZero (Rep.hellerPowLattice S cov covDual hΩ hΩinv (-1) N).obj ↔
      Epi (Rep.relativeInjectiveHull (covDual N)) := by
  change IsZero (cokernel (Rep.relativeInjectiveHull (covDual N))) ↔ _
  exact ⟨fun h => Preadditive.epi_of_isZero_cokernel _ h, fun _ => isZero_cokernel_of_epi _⟩

/-- For `N` projective over `R` (an `RG`-lattice over a DVR), `0 → N → I_N → Ω⁻¹ N → 0` is a short
exact sequence in `Rep R G`, with `N → I_N` the relative injective hull (Webb's defining sequence
of `Ω⁻¹ N`). -/
theorem hellerPowLattice_neg_one_shortExact (N : S.FullSubcategory) [Module.Projective R N.obj.V] :
    ∃ (p : (ihom (covDual N).P).obj (𝟙_ (Rep.{u} R G)) ⟶
        (Rep.hellerPowLattice S cov covDual hΩ hΩinv (-1) N).obj)
      (w : Rep.relativeInjectiveHull (covDual N) ≫ p = 0),
      (ShortComplex.mk _ _ w).ShortExact := by
  have hm : Mono (Rep.relativeInjectiveHull (covDual N)) :=
    (Rep.mono_iff_injective _).mpr (relativeInjectiveHull_injective (covDual N))
  refine ⟨cokernel.π (Rep.relativeInjectiveHull (covDual N)), cokernel.condition _, ?_⟩
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) hm
    (inferInstanceAs (Epi (cokernel.π _)))

end HellerLattice

/-- `R` in degree `0` is perfect. -/
theorem isPerfect_single_self (R : Type u) [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    (DerivedCategory.Q.obj ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of R R))).IsPerfect := by
  refine ⟨_, ⟨⟨0, 0, inferInstance, inferInstance⟩, fun n => ?_⟩, ⟨Iso.refl _⟩⟩
  by_cases hn : n = 0
  · subst hn
    let e := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (ModuleCat.of R R)).toLinearEquiv.symm
    exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv' e⟩
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R R) n hn)
    exact ⟨inferInstance, inferInstance⟩

/-- An infinite-dimensional vector space in degree `0` is not perfect: its `H⁰` would be a
subquotient of a finite-dimensional space. -/
theorem not_isPerfect_single_finsupp (k : Type) [Field k]
    [HasDerivedCategory.{w} (ModuleCat.{0} k)] :
    ¬ (DerivedCategory.Q.obj
      ((HomologicalComplex.single (ModuleCat.{0} k) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of k (ℕ →₀ k)))).IsPerfect := by
  rintro ⟨K, ⟨-, hK⟩, ⟨e⟩⟩
  let e0 : K.homology 0 ≅ ModuleCat.of k (ℕ →₀ k) :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) 0).app K).symm ≪≫
      (DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) 0).app _ ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ _ _
  have := (hK 0).1
  have : Module.Finite k (K.cycles 0) :=
    Module.Finite.of_injective (K.iCycles 0).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have : Module.Finite k (K.homology 0) :=
    Module.Finite.of_surjective (K.homologyπ 0).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  have hfin : Module.Finite k (ℕ →₀ k) := Module.Finite.equiv e0.toLinearEquiv
  rcases Module.finite_finsupp_iff.mp hfin with h | h | ⟨-, h⟩
  · exact not_isEmpty_of_nonempty ℕ h
  · exact not_subsingleton k h
  · exact not_finite ℕ

/-- The ideal `(2)` of `ℤ/4`, the maximal ideal of the local ring `ℤ/4`. -/
abbrev idealTwo : Ideal (ZMod 4) := Ideal.span {2}

/-- The quotient `ℤ/4 → ℤ/4 ⧸ (2) ≅ ℤ/2` is a projective cover in `ModuleCat (ℤ/4)`: `ℤ/4` is free,
and a map onto `ℤ/2` hits an element `2c + 1`, a unit. -/
theorem isProjectiveCover_zmod_four : IsProjectiveCover (ModuleCat.ofHom idealTwo.mkQ) := by
  refine ⟨inferInstance, (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _), ?_⟩
  intro Q g hg
  rw [ModuleCat.epi_iff_surjective] at hg ⊢
  obtain ⟨q, hq⟩ := hg (idealTwo.mkQ 1)
  have hm : g.hom q - 1 ∈ idealTwo := (Submodule.Quotient.eq _).mp hq
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hm
  have hu : g.hom q * g.hom q = 1 := by
    have key : ∀ c : ZMod 4, (c * 2 + 1) * (c * 2 + 1) = 1 := by decide
    rw [show g.hom q = c * 2 + 1 by rw [hc]; ring]
    exact key c
  intro y
  refine ⟨(g.hom q * y) • q, ?_⟩
  change g.hom ((g.hom q * y) • q) = y
  rw [map_smul, smul_eq_mul, mul_comm (g.hom q) y, mul_assoc, hu, mul_one]

/-- The cover `ℤ/4 → ℤ/2` is not an isomorphism: `2 ↦ 0`. -/
theorem not_isIso_zmod_four : ¬ IsIso (ModuleCat.ofHom idealTwo.mkQ) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective (ModuleCat.ofHom idealTwo.mkQ)).mp inferInstance
  have h2 : idealTwo.mkQ (2 : ZMod 4) = idealTwo.mkQ 0 :=
    (Submodule.Quotient.eq _).mpr (by simp)
  exact absurd (hi h2) (by decide)

/-- The projective cover `ℤ/4 → ℤ/4 ⧸ (2)` of the simple `ℤ/4`-module `ℤ/2` (not an isomorphism,
`not_isIso_zmod_four`). -/
noncomputable def projectiveCoverZModFour :
    ProjectiveCover (ModuleCat.of (ZMod 4) (ZMod 4 ⧸ idealTwo)) :=
  ⟨ModuleCat.of (ZMod 4) (ZMod 4), ModuleCat.ofHom idealTwo.mkQ, isProjectiveCover_zmod_four⟩

end ProjectiveCoverSanity
