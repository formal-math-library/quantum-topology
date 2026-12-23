/-
Tests for isomorphisms of local homology.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.SingularHomology.CirclePower
import Canon.Lemmas.SingularHomology.DetectionDimension
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Published2.InvarianceOfDomain.LocalHomology

/-!
# Tests for isomorphisms of local homology

Injective continuous maps between open subsets of normed spaces of one dimension are isomorphisms
of local homology, and there are none between different dimensions; the maps `x ↦ x²` of the line
and of the complex plane, of local degrees `0` and `2` at the origin, are none there.
-/

namespace Published2.InvarianceOfDomain.LocalHomologySanity

open AlgebraicTopology CategoryTheory Limits Module Set Topology

universe u

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {f : X → Y} {x : X}

/-- Bijective homomorphisms of local homology may be composed and cancelled. -/
private theorem bijective_comp_iff (g : C(X, Y)) (h : C(Y, Z)) {A : Set X} {B : Set Y} {C : Set Z}
    (hg : MapsTo g A B) (hh : MapsTo h B C) (i : ℕ)
    (hb : Function.Bijective (relativeHomology.map ℤ g (subset_univ A) (subset_univ B)
      (mapsTo_univ _ _) hg i).hom) :
    Function.Bijective (relativeHomology.map ℤ (h.comp g) (subset_univ A) (subset_univ C)
      (mapsTo_univ _ _) (hh.comp hg) i).hom ↔
    Function.Bijective (relativeHomology.map ℤ h (subset_univ B) (subset_univ C)
      (mapsTo_univ _ _) hh i).hom := by
  rw [← Function.Bijective.of_comp_iff _ hb, ← LinearMap.coe_comp, ← ModuleCat.hom_comp,
    ← relativeHomology.map_comp]

/-! ### The groups -/

/-- For a continuous map of the whole space that takes its value at `x` only there, the condition
speaks of the homomorphisms `H_i(X, X ∖ {x}) → H_i(Y, Y ∖ {f x})`. -/
theorem isLocalHomologyIso_iff [T1Space X] (f : C(X, Y)) (hne : ∀ y, f y = f x → y = x) :
    IsLocalHomologyIso f x ↔ ∀ i : ℕ, Function.Bijective
      (relativeHomology.map ℤ f (subset_univ ({x}ᶜ : Set X)) (subset_univ ({f x}ᶜ : Set Y))
        (mapsTo_univ _ _) (fun y hy h => hy (hne y h)) i).hom := by
  have hU : ∀ (U : Set X) (hx : x ∈ U), MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
      {⟨x, hx⟩}ᶜ {x}ᶜ := fun U hx y hy h => hy (Subtype.ext h)
  have hf : MapsTo f {x}ᶜ {f x}ᶜ := fun y hy h => hy (hne y h)
  constructor
  · rintro ⟨U, hU', hx, hc, h₁, h₂⟩ i
    have h₃ := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) hU'.isOpenEmbedding_subtypeVal ⟨x, hx⟩
      isClosed_singleton (hU U hx) i
    exact (bijective_comp_iff _ f (hU U hx) hf i h₃).1 (h₂ i)
  · intro h
    refine ⟨univ, isOpen_univ, mem_univ x, f.continuous.continuousOn, fun y _ => hne y,
      fun i => ?_⟩
    have h₃ := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ
      (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X))
      isOpen_univ.isOpenEmbedding_subtypeVal ⟨x, mem_univ x⟩ isClosed_singleton
      (hU univ (mem_univ x)) i
    exact (bijective_comp_iff _ f (hU univ (mem_univ x)) hf i h₃).2 (h i)

/-- The local homology groups at the two points are then isomorphic. -/
theorem nonempty_linearEquiv_of_isLocalHomologyIso [T1Space X] (h : IsLocalHomologyIso f x)
    (i : ℕ) : Nonempty (relativeHomology ℤ univ ({x}ᶜ : Set X) (subset_univ _) i ≃ₗ[ℤ]
      relativeHomology ℤ univ ({f x}ᶜ : Set Y) (subset_univ _) i) := by
  obtain ⟨U, hU, hx, hc, h₁, h₂⟩ := h
  exact ⟨(LinearEquiv.ofBijective _ (homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) hU.isOpenEmbedding_subtypeVal ⟨x, hx⟩
    isClosed_singleton (fun y hy h => hy (Subtype.ext h)) i)).symm.trans
    (LinearEquiv.ofBijective _ (h₂ i))⟩

/-! ### Maps that are isomorphisms of local homology -/

/-- Open embeddings of a neighbourhood are isomorphisms of local homology. -/
theorem isLocalHomologyIso_of_isOpenEmbedding [T1Space Y] {U : Set X} (hU : IsOpen U) (hx : x ∈ U)
    (hf : IsOpenEmbedding (U.domRestrict f)) : IsLocalHomologyIso f x := by
  have hi : ∀ y ∈ U, f y = f x → y = x := fun y hy h =>
    congrArg Subtype.val (hf.injective (a₁ := ⟨y, hy⟩) (a₂ := ⟨x, hx⟩) h)
  exact ⟨U, hU, hx, continuousOn_iff_continuous_domRestrict.2 hf.continuous, hi, fun i =>
    homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ
      (⟨U.domRestrict f, hf.continuous⟩ : C(U, Y)) hf ⟨x, hx⟩ isClosed_singleton _ i⟩

/-- A map between normed spaces of the same finite dimension that is injective and continuous on an
open set is an isomorphism of local homology at the points of this set. -/
theorem isLocalHomologyIso_of_injOn {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : finrank ℝ E = finrank ℝ F) {U : Set E} (hU : IsOpen U) {f : E → F}
    (hc : ContinuousOn f U) (hi : InjOn f U) {x : E} (hx : x ∈ U) : IsLocalHomologyIso f x := by
  have hN : ∀ p : U, ∃ φ : OpenPartialHomeomorph U E, p ∈ φ.source := fun p =>
    have : Nonempty U := ⟨p⟩
    ⟨hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, by simp⟩
  have hc' := continuousOn_iff_continuous_domRestrict.1 hc
  have hi' := injOn_iff_injective.1 hi
  exact isLocalHomologyIso_of_isOpenEmbedding hU hx (.of_continuous_injective_isOpenMap hc' hi'
    (Brouwer.isOpenMap_of_continuous_of_injective h continuous_id Function.injective_id hN
      (fun q => ⟨OpenPartialHomeomorph.refl F, mem_univ q⟩) hc' hi'))

/-- The homeomorphism `x ↦ x³` of the line is one at the origin, though its derivative vanishes. -/
theorem isLocalHomologyIso_cube : IsLocalHomologyIso (fun t : ℝ => t ^ 3) 0 :=
  isLocalHomologyIso_of_injOn rfl isOpen_univ (by fun_prop)
    (Odd.strictMono_pow (by decide)).injective.injOn (mem_univ _)

/-! ### Maps that are none -/

/-- There are no isomorphisms of local homology between normed spaces of different dimensions. -/
theorem finrank_eq_of_isLocalHomologyIso {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {x : E} (h : IsLocalHomologyIso f x) : finrank ℝ E = finrank ℝ F := by
  by_contra hne
  obtain ⟨e⟩ := nonempty_linearEquiv_of_isLocalHomologyIso h (finrank ℝ E)
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton ℤ x
  have := ModuleCat.isZero_iff_subsingleton.1
    (homologyAlong.isZero_singleton_of_ne_finrank ℤ (f x) hne)
  exact one_ne_zero (hμ.1 (e.injective (Subsingleton.elim _ _)) : (1 : ℤ) = 0)

/-- The inclusion of a line in the plane is none. -/
theorem not_isLocalHomologyIso_line_plane : ¬ IsLocalHomologyIso (fun t : ℝ => (t, (0 : ℝ))) 0 :=
  fun h => by simpa using finrank_eq_of_isLocalHomologyIso h

/-- The local homology of the half-line `[0, ∞)` at its end point vanishes. -/
private theorem isZero_halfLine (i : ℕ) : IsZero (relativeHomology ℤ univ
    ({⟨0, self_mem_Ici⟩}ᶜ : Set (Ici (0 : ℝ))) (subset_univ _) i) := by
  have : ContractibleSpace (univ : Set (Ici (0 : ℝ))) :=
    have := (convex_Ici (0 : ℝ)).contractibleSpace ⟨0, self_mem_Ici⟩
    (Homeomorph.Set.univ _).contractibleSpace
  have h : ∀ t : Ici (0 : ℝ), t ∈ ({⟨0, self_mem_Ici⟩}ᶜ : Set (Ici (0 : ℝ))) ↔ (t : ℝ) ∈ Ioi 0 :=
    fun t => by
      rw [mem_compl_singleton_iff, Ne, Subtype.ext_iff, mem_Ioi]
      exact ⟨fun h => lt_of_le_of_ne t.2 (Ne.symm h), fun h => h.ne'⟩
  have : ContractibleSpace ↥({⟨0, self_mem_Ici⟩}ᶜ : Set (Ici (0 : ℝ))) := by
    have := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.2 one_pos⟩
    let e : ↥({⟨0, self_mem_Ici⟩}ᶜ : Set (Ici (0 : ℝ))) ≃ₜ Ioi (0 : ℝ) :=
      { toFun := fun t => ⟨t.1.1, (h t.1).1 t.2⟩
        invFun := fun t => ⟨⟨t.1, Ioi_subset_Ici_self t.2⟩, (h _).2 t.2⟩
        left_inv := fun t => rfl
        right_inv := fun t => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact e.contractibleSpace
  exact relativeHomology.isZero_of_contractibleSpace ℤ _ i

/-- The local homology of the line does not vanish. -/
private theorem not_isZero_line : ¬ IsZero (relativeHomology ℤ univ ({0}ᶜ : Set ℝ) (subset_univ _)
    (finrank ℝ ℝ)) := fun h => by
  have := ModuleCat.isZero_iff_subsingleton.1 h
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton ℤ (0 : ℝ)
  exact one_ne_zero (hμ.1 (Subsingleton.elim (α := relativeHomology ℤ univ ({0}ᶜ : Set ℝ)
    (subset_univ _) (finrank ℝ ℝ)) _ _) : (1 : ℤ) = 0)

/-- The inclusion of the half-line in the line is none at the end point. -/
theorem not_isLocalHomologyIso_halfLine :
    ¬ IsLocalHomologyIso (fun t : Ici (0 : ℝ) => (t : ℝ)) ⟨0, self_mem_Ici⟩ := fun h => by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_isLocalHomologyIso h (finrank ℝ ℝ)
  exact not_isZero_line ((isZero_halfLine _).of_iso e.toModuleIso.symm)

/-- The map `x ↦ x²` of the line to the half-line is none at the origin. -/
theorem not_isLocalHomologyIso_fold :
    ¬ IsLocalHomologyIso (fun t : ℝ => (⟨t ^ 2, sq_nonneg t⟩ : Ici (0 : ℝ))) 0 := fun h => by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_isLocalHomologyIso h (finrank ℝ ℝ)
  refine not_isZero_line (IsZero.of_iso ?_ e.toModuleIso)
  convert isZero_halfLine (finrank ℝ ℝ) using 4
  simp

/-- The map `x ↦ x²` of the line, whose local degree at the origin is `0`, is none there. -/
theorem not_isLocalHomologyIso_sq : ¬ IsLocalHomologyIso (fun t : ℝ => t ^ 2) 0 := fun h => by
  let f : C(ℝ, ℝ) := ⟨fun t => t ^ 2, by fun_prop⟩
  let g : C(ℝ, Ici (0 : ℝ)) := ⟨fun t => ⟨t ^ 2, sq_nonneg t⟩, by fun_prop⟩
  let v : C(Ici (0 : ℝ), ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hg : MapsTo g {0}ᶜ {⟨0, self_mem_Ici⟩}ᶜ := fun t ht h => ht (by
    simpa [g] using congrArg Subtype.val h)
  have hv : MapsTo v {⟨0, self_mem_Ici⟩}ᶜ {f 0}ᶜ := fun t ht h => ht (Subtype.ext (by
    simpa [f, v] using h))
  have h₁ := (isLocalHomologyIso_iff f fun t ht => by simpa [f] using ht).1 h (finrank ℝ ℝ)
  have h₂ := relativeHomology.map_comp ℤ g v (subset_univ _) (subset_univ _) (subset_univ _)
    (mapsTo_univ _ _) hg (mapsTo_univ _ _) hv (finrank ℝ ℝ)
  rw [(isZero_halfLine _).eq_zero_of_tgt (relativeHomology.map ℤ g _ _ _ hg _), zero_comp] at h₂
  have h₃ : relativeHomology.map ℤ f (subset_univ ({0}ᶜ : Set ℝ)) (subset_univ ({f 0}ᶜ : Set ℝ))
    (mapsTo_univ _ _) (hv.comp hg) (finrank ℝ ℝ) = 0 := h₂
  rw [h₃] at h₁
  exact not_isZero_line (ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => h₁.1 rfl⟩)

/-- The map `z ↦ z²` of the complex plane, whose local degree at the origin is `2`, is none
there. -/
theorem not_isLocalHomologyIso_complex_sq : ¬ IsLocalHomologyIso (fun z : ℂ => z ^ 2) 0 := fun h => by
  let f : C(ℂ, ℂ) := ⟨fun z => z ^ 2, by fun_prop⟩
  have hf : MapsTo f {0}ᶜ {f 0}ᶜ := fun z hz h => hz (by simpa [f] using h)
  have h₁ := (isLocalHomologyIso_iff f fun t ht => by simpa [f] using ht).1 h 2
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  -- the map of the punctured planes is surjective on the first homology
  have h₂ : Function.Surjective (H.map (TopCat.ofHom (restrictPair f hf))).hom := by
    intro y
    have : Subsingleton ((singularChainComplexB ℤ (univ : Set ℂ)).homology 1) :=
      have := (Homeomorph.Set.univ ℂ).contractibleSpace
      subsingleton_singularHomology_of_contractibleSpace _ one_ne_zero _
    obtain ⟨z, rfl⟩ := (relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ univ ({f 0}ᶜ : Set ℂ)
      (subset_univ _) 1 y).1 (Subsingleton.elim _ _)
    obtain ⟨w, rfl⟩ := h₁.2 z
    exact ⟨(relativeHomology.boundary ℤ univ ({0}ᶜ : Set ℂ) (subset_univ _) 1).hom w,
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (relativeHomology.boundary_naturality ℤ f
        (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hf 1)) w⟩
  -- the retractions of the punctured planes to the circle
  have hf₀ : f 0 = 0 := by simp [f]
  have hr : ∀ (a : ℂ), a = 0 → ∀ z : ({a}ᶜ : Set ℂ), (‖(z : ℂ)‖ : ℂ) ≠ 0 := fun a ha z => by
    have := z.2
    simp_all
  let r : ∀ a : ℂ, a = 0 → C(({a}ᶜ : Set ℂ), Circle) := fun a ha =>
    ⟨fun z => ⟨z / ‖(z : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (by exact_mod_cast hr a ha z)])⟩,
      Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) (hr a ha)) _⟩
  have hr' : ∀ (a : ℂ) (ha : a = 0) (z : ({a}ᶜ : Set ℂ)), (r a ha z : ℂ) = z / ‖(z : ℂ)‖ :=
    fun _ _ _ => rfl
  let v : C(Circle, ({f 0}ᶜ : Set ℂ)) := ⟨fun u => ⟨u, by simp [f]⟩, by fun_prop⟩
  have h₃ : Function.Surjective (H.map (TopCat.ofHom (r (f 0) hf₀))).hom := fun y => by
    refine ⟨(H.map (TopCat.ofHom v)).hom y, ?_⟩
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, ← TopCat.ofHom_comp,
      show (r (f 0) hf₀).comp v = ContinuousMap.id _ from
        ContinuousMap.ext fun u => Circle.ext ((hr' _ hf₀ _).trans (by simp [v, Circle.norm_coe]))]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (H.map_id _)) y
  have h₄ : (⟨fun u : Circle => u ^ (2 : ℤ), continuous_zpow 2⟩ : C(Circle, Circle)).comp (r 0 rfl)
      = (r (f 0) hf₀).comp (restrictPair f hf) :=
    ContinuousMap.ext fun z => Circle.ext (by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hr' _ hf₀, ContinuousMap.coe_mk,
        Circle.coe_zpow, hr' _ rfl, zpow_ofNat, div_pow,
        show (restrictPair f hf z : ℂ) = (z : ℂ) ^ 2 from rfl, norm_pow, Complex.ofReal_pow])
  -- so multiplication by two is surjective on the first homology of the circle
  let φ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  obtain ⟨a, ha⟩ := (Hurewicz.circleHomologyOneEquiv φ).surjective 1
  obtain ⟨b, hb⟩ := h₃ a
  obtain ⟨c, rfl⟩ := h₂ b
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, ← TopCat.ofHom_comp, ← h₄,
    TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hb
  have h₅ := (Hurewicz.circle_zpow_map φ 2 _).symm.trans hb
  rw [← h₅, map_zsmul, smul_eq_mul] at ha
  omega

end Published2.InvarianceOfDomain.LocalHomologySanity
