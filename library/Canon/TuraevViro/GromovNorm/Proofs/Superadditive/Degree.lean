/-
The value of a relative cocycle on the image of a fundamental chain under a map of degree one.
-/
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Duality
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Orientation

/-!
# Maps that are injective over one interior point

A map of compact manifolds that is an open embedding near an interior point, the only point over
its image, sends a fundamental chain to a fundamental chain or its negative, up to a boundary and a
chain in the boundary, as soon as the boundary of the image lies in the boundary.  So relative
cocycles take equal absolute values on the two.

## Main results

* `TuraevViro.Superadditive.abs_linearCombination_push`: the values.
* `TuraevViro.Superadditive.abs_linearCombination_eq`: any two fundamental chains.
* `TuraevViro.Superadditive.range_subset_boundary_of_subset_insert`: a point next to the boundary
  carries no boundary of a chain.
-/

open AlgebraicTopology Set Topology TopManifold SingularSubdivision Finsupp
open Manifold3.Additivity Manifold3.GromovThurston

noncomputable section

universe u

namespace TuraevViro.Superadditive

variable {n : ℕ} {M A : Type u} [TopologicalSpace M] [TopologicalSpace A]

/-- The local class of the image of a fundamental chain at the image of a point with one preimage
near which the map is an open embedding is a local orientation or its negative. -/
theorem localImage_push [T2Space M] [T2Space A] (hA : IsTopologicalManifold (n + 1) A)
    (f : C(M, A)) (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ)
    (ν : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) A)ᶜ) {z : SChain M (n + 1)}
    (hz : ∀ τ ∈ (sbdry M n z).support, range τ ⊆ manifoldBoundary (n + 1) M)
    (hμ : IsRelativeFundamentalClass μ (relativeClass (manifoldBoundary (n + 1) M) z))
    {U : Set M} (hU : IsOpen U) (hUM : U ⊆ (manifoldBoundary (n + 1) M)ᶜ)
    (hfU : IsOpenEmbedding (U.domRestrict f)) {x : M} (hx : x ∈ U)
    (hfib : ∀ x', f x' = f x → x' = x) (y : ↥(manifoldBoundary (n + 1) A)ᶜ) (hy : f x = y) :
    relativeClass ({(y : A)}ᶜ : Set A) (push f (n + 1) z) = localImage ν y ∨
      relativeClass ({(y : A)}ᶜ : Set A) (push f (n + 1) z) = -localImage ν y := by
  have hfint : ∀ u : U, f u ∉ manifoldBoundary (n + 1) A := fun u h =>
    hUM u.2 ((mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal u).2
      ((mem_boundary_iff_of_isOpenEmbedding hfU u).1 h))
  let x' : ↥(manifoldBoundary (n + 1) M)ᶜ := ⟨x, hUM hx⟩
  let g₁ : U → ↥(manifoldBoundary (n + 1) M)ᶜ := fun u => ⟨u, hUM u.2⟩
  let g₂ : U → ↥(manifoldBoundary (n + 1) A)ᶜ := fun u => ⟨f u, hfint u⟩
  have hAint : IsOpen (manifoldBoundary (n + 1) A)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart fun w => hA.exists_halfSpace_chart w).isOpen_compl
  have hg₁ : IsOpenEmbedding g₁ := ⟨IsEmbedding.inclusion hUM, by
    rw [show range g₁ = Subtype.val ⁻¹' U from range_inclusion hUM]
    exact hU.preimage continuous_subtype_val⟩
  have hg₂ : IsOpenEmbedding g₂ :=
    IsOpenEmbedding.of_comp g₂ hAint.isOpenEmbedding_subtypeVal (by exact hfU)
  -- the orientation of the source, pulled back to the neighbourhood
  obtain ⟨a, ha⟩ := (homologyAlong.bijective_map ℤ g₁ hg₁ ⟨x, hx⟩ (n + 1)).2 (μ.toFun x').val
  have hspan : Submodule.span ℤ {a} = ⊤ := by
    refine (span_singleton_apply_eq_top_iff _
      (homologyAlong.bijective_map ℤ g₁ hg₁ ⟨x, hx⟩ (n + 1)) a).1 ?_
    rw [ha]
    exact (μ.toFun x').span_eq_top
  obtain rfl : y = g₂ ⟨x, hx⟩ := Subtype.ext hy.symm
  -- the class of the image
  let ιM : C(↥(manifoldBoundary (n + 1) M)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιA : C(↥(manifoldBoundary (n + 1) A)ᶜ, A) := ⟨Subtype.val, continuous_subtype_val⟩
  let G₁ : C(U, ↥(manifoldBoundary (n + 1) M)ᶜ) := ⟨g₁, hg₁.continuous⟩
  let G₂ : C(U, ↥(manifoldBoundary (n + 1) A)ᶜ) := ⟨g₂, hg₂.continuous⟩
  have hm : MapsTo f ({x}ᶜ : Set M) ({f x}ᶜ : Set A) := fun w hw h => hw (hfib w h)
  have h1 : relativeClass ({f x}ᶜ : Set A) (push f (n + 1) z) =
      (relativeHomology.map ℤ ιA (subset_univ ({g₂ ⟨x, hx⟩}ᶜ : Set _)) (subset_univ ({f x}ᶜ))
        (mapsTo_univ _ _) (mapsTo_val_compl_singleton (g₂ ⟨x, hx⟩)) (n + 1)).hom
        ((homologyAlong.map ℤ g₂ hg₂.continuous hg₂.injective ⟨x, hx⟩ (n + 1)).hom a) := by
    have hzx : ∀ τ ∈ (sbdry M n z).support, range τ ⊆ ({x}ᶜ : Set M) := fun τ hτ =>
      (hz τ hτ).trans fun w hw h => hUM hx (mem_singleton_iff.1 h ▸ hw)
    rw [← map_relativeClass f hm z hzx,
      (isRelativeFundamentalClass_relativeClass_iff μ z hz).1 hμ x', localImage, ← ha]
    have hU' : MapsTo (f.comp (ιM.comp G₁)) ({⟨x, hx⟩}ᶜ : Set U) ({f x}ᶜ : Set A) :=
      fun w hw h => hw (Subtype.ext (hfib _ h))
    have hG₁ : MapsTo G₁ ({⟨x, hx⟩}ᶜ : Set U) ({g₁ ⟨x, hx⟩}ᶜ : Set _) := fun w hw h =>
      hw (hg₁.injective h)
    have hG₂ : MapsTo G₂ ({⟨x, hx⟩}ᶜ : Set U) ({g₂ ⟨x, hx⟩}ᶜ : Set _) := fun w hw h =>
      hw (hg₂.injective h)
    have hM' : MapsTo (ιM.comp G₁) ({⟨x, hx⟩}ᶜ : Set U) ({x}ᶜ : Set M) := fun w hw h =>
      hw (Subtype.ext h)
    have e₁ := congrArg (fun φ => φ.hom a) (relativeHomology.map_comp ℤ G₁ ιM
      (subset_univ ({⟨x, hx⟩}ᶜ : Set U)) (subset_univ ({g₁ ⟨x, hx⟩}ᶜ : Set _))
      (subset_univ ({x}ᶜ : Set M)) (mapsTo_univ _ _) hG₁ (mapsTo_univ _ _)
      (mapsTo_val_compl_singleton x') (n + 1))
    have e₂ := congrArg (fun φ => φ.hom a) (relativeHomology.map_comp ℤ (ιM.comp G₁) f
      (subset_univ ({⟨x, hx⟩}ᶜ : Set U)) (subset_univ ({x}ᶜ : Set M))
      (subset_univ ({f x}ᶜ : Set A)) (mapsTo_univ _ _) hM' (mapsTo_univ _ _) hm (n + 1))
    have e₃ := congrArg (fun φ => φ.hom a) (relativeHomology.map_comp ℤ G₂ ιA
      (subset_univ ({⟨x, hx⟩}ᶜ : Set U)) (subset_univ ({g₂ ⟨x, hx⟩}ᶜ : Set _))
      (subset_univ ({f x}ᶜ : Set A)) (mapsTo_univ _ _) hG₂ (mapsTo_univ _ _)
      (mapsTo_val_compl_singleton (g₂ ⟨x, hx⟩)) (n + 1))
    exact ((congrArg _ e₁.symm).trans e₂.symm).trans e₃
  have hgen : Submodule.span ℤ
      {(homologyAlong.map ℤ g₂ hg₂.continuous hg₂.injective ⟨x, hx⟩ (n + 1)).hom a} = ⊤ :=
    (span_singleton_apply_eq_top_iff _
      (homologyAlong.bijective_map ℤ g₂ hg₂ ⟨x, hx⟩ (n + 1)) a).2 hspan
  rcases Export.localOrientation_eq_or_eq_neg (exists_chart_interior hA (g₂ ⟨x, hx⟩))
    (ν.toFun (g₂ ⟨x, hx⟩)) hgen with h | h
  · exact Or.inl (h1.trans (congrArg _ h))
  · exact Or.inr ((h1.trans (congrArg _ h)).trans (map_neg _ _))

/-- **The values on the image of a fundamental chain.**  Under a map that is injective over one
interior point and an open embedding near it, relative cocycles take on the image of a
fundamental chain the value on a fundamental chain, up to the sign. -/
theorem abs_linearCombination_push [T2Space M] [CompactSpace A] [ConnectedSpace A]
    (hA : IsTopologicalManifold (n + 1) A) (f : C(M, A))
    {μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ}
    {ν : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) A)ᶜ} {z : SChain M (n + 1)}
    {zA : SChain A (n + 1)}
    (hz : ∀ τ ∈ (sbdry M n z).support, range τ ⊆ manifoldBoundary (n + 1) M)
    (hμ : IsRelativeFundamentalClass μ (relativeClass (manifoldBoundary (n + 1) M) z))
    (hzA : ∀ τ ∈ (sbdry A n zA).support, range τ ⊆ manifoldBoundary (n + 1) A)
    (hν : IsRelativeFundamentalClass ν (relativeClass (manifoldBoundary (n + 1) A) zA))
    (hfz : ∀ τ ∈ (sbdry A n (push f (n + 1) z)).support, range τ ⊆ manifoldBoundary (n + 1) A)
    {U : Set M} (hU : IsOpen U) (hUM : U ⊆ (manifoldBoundary (n + 1) M)ᶜ)
    (hfU : IsOpenEmbedding (U.domRestrict f)) {x : M} (hx : x ∈ U)
    (hfib : ∀ x', f x' = f x → x' = x) {F : C(Splx (n + 1), A) → ℝ}
    (hF : ∀ σ, cobdry A (n + 1) F σ = 0)
    (hFB : ∀ σ : C(Splx (n + 1), A), range σ ⊆ manifoldBoundary (n + 1) A → F σ = 0) :
    |linearCombination ℤ F (push f (n + 1) z)| = |linearCombination ℤ F zA| := by
  classical
  have := hA.t2Space
  have hy : f x ∉ manifoldBoundary (n + 1) A := fun h =>
    hUM hx ((mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal ⟨x, hx⟩).2
      ((mem_boundary_iff_of_isOpenEmbedding hfU ⟨x, hx⟩).1 h))
  let y : ↥(manifoldBoundary (n + 1) A)ᶜ := ⟨f x, hy⟩
  have hloc : ∀ (c : SChain A (n + 1)),
      (∀ τ ∈ (sbdry A n c).support, range τ ⊆ manifoldBoundary (n + 1) A) →
      relativeClass ({(y : A)}ᶜ : Set A) c = 0 → linearCombination ℤ F c = 0 := by
    intro c hc h0
    have h := relativeHomology_eq_zero_of_local hA (isPreconnected_compl_boundary hA) hy
      (relativeClass (manifoldBoundary (n + 1) A) c) (by
        refine Eq.trans ?_ h0
        exact map_id_relativeClass _ c hc)
    obtain ⟨b, e, rfl, he⟩ := (relativeClass_eq_zero_iff c hc).1 h
    rw [map_add, ← linearCombination_cobdry, show cobdry A (n + 1) F = 0 from funext hF,
      linearCombination_zero, LinearMap.zero_apply, zero_add, linearCombination_apply]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    simp only [hFB τ (he τ hτ), smul_zero]
  have hB : ∀ (c : SChain A (n + 1)),
      (∀ τ ∈ (sbdry A n c).support, range τ ⊆ manifoldBoundary (n + 1) A) →
        ∀ τ ∈ (sbdry A n c).support, range τ ⊆ ({(y : A)}ᶜ : Set A) := fun c hc τ hτ =>
    (hc τ hτ).trans fun w hw h => by rw [mem_singleton_iff] at h; subst h; exact hy hw
  have hνy := (isRelativeFundamentalClass_relativeClass_iff ν zA hzA).1 hν y
  rcases localImage_push hA f μ ν hz hμ hU hUM hfU hx hfib y rfl with h | h
  · have h2 := hloc (push f (n + 1) z - zA) (fun τ hτ => by
      rw [map_sub] at hτ
      exact (Finset.mem_union.1 (Finsupp.support_sub hτ)).elim (hfz τ) (hzA τ))
      (by rw [relativeClass_sub _ _ (hB _ hfz) (hB _ hzA), h, hνy, sub_self])
    rw [map_sub, sub_eq_zero] at h2
    rw [h2]
  · have hneg : ∀ τ ∈ (sbdry A n (-zA)).support, range τ ⊆ manifoldBoundary (n + 1) A :=
      fun τ hτ => hzA τ (by rwa [map_neg, Finsupp.support_neg] at hτ)
    have hnegc : relativeClass ({(y : A)}ᶜ : Set A) (-zA) = -localImage ν y := by
      have hz0 : ∀ τ ∈ (sbdry A n (0 : SChain A (n + 1))).support,
          range τ ⊆ ({(y : A)}ᶜ : Set A) := by simp
      rw [← zero_sub zA, relativeClass_sub 0 zA hz0 (hB _ hzA), hνy]
      have h00 : relativeClass ({(y : A)}ᶜ : Set A) (0 : SChain A (n + 1)) = 0 := by
        simpa using relativeClass_sub (0 : SChain A (n + 1)) 0 hz0 hz0
      rw [h00, zero_sub]
    have h2 := hloc (push f (n + 1) z - -zA) (fun τ hτ => by
      rw [map_sub] at hτ
      exact (Finset.mem_union.1 (Finsupp.support_sub hτ)).elim (hfz τ) (hneg τ))
      (by rw [relativeClass_sub _ _ (hB _ hfz) (hB _ hneg), h, hnegc, sub_self])
    rw [map_sub, map_neg, sub_eq_zero] at h2
    rw [h2, abs_neg]

/-- **Any two fundamental chains** give relative cocycles equal absolute values. -/
theorem abs_linearCombination_eq [CompactSpace A] [ConnectedSpace A]
    (hA : IsTopologicalManifold (n + 1) A)
    {μ ν : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) A)ᶜ} {z zA : SChain A (n + 1)}
    (hz : ∀ τ ∈ (sbdry A n z).support, range τ ⊆ manifoldBoundary (n + 1) A)
    (hμ : IsRelativeFundamentalClass μ (relativeClass (manifoldBoundary (n + 1) A) z))
    (hzA : ∀ τ ∈ (sbdry A n zA).support, range τ ⊆ manifoldBoundary (n + 1) A)
    (hν : IsRelativeFundamentalClass ν (relativeClass (manifoldBoundary (n + 1) A) zA))
    {F : C(Splx (n + 1), A) → ℝ} (hF : ∀ σ, cobdry A (n + 1) F σ = 0)
    (hFB : ∀ σ : C(Splx (n + 1), A), range σ ⊆ manifoldBoundary (n + 1) A → F σ = 0) :
    |linearCombination ℤ F z| = |linearCombination ℤ F zA| := by
  have := hA.t2Space
  obtain ⟨G, -, hG, -⟩ := exists_push_off_boundary (n := n + 1) hA
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have hint : IsOpen (manifoldBoundary (n + 1) A)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart fun w => hA.exists_halfSpace_chart w).isOpen_compl
  have h := abs_linearCombination_push hA (ContinuousMap.id A) hz hμ hzA hν
    (by rwa [push_id]) hint subset_rfl hint.isOpenEmbedding_subtypeVal (hG a)
    (fun _ h => h) hF hFB
  rwa [push_id] at h

/-- **A point next to the boundary carries no boundary of a chain**: if the faces of a chain lie
in the union of the boundary and one further point, they lie in the boundary. -/
theorem range_subset_boundary_of_subset_insert [T2Space A] {Y : Set A} (hY : IsClosed Y) {a : A}
    (ha : a ∉ Y) {c : SChain A (2 + 1)}
    (hc : ∀ τ ∈ (sbdry A 2 c).support, range τ ⊆ insert a Y) :
    ∀ τ ∈ (sbdry A 2 c).support, range τ ⊆ Y := by
  classical
  let c₁ : C(Splx 1, A) := ContinuousMap.const _ a
  let c₂ : C(Splx 2, A) := ContinuousMap.const _ a
  have hor : ∀ τ ∈ (sbdry A 2 c).support, range τ ⊆ Y ∨ τ = c₂ := by
    intro τ hτ
    have : PreconnectedSpace (Splx 2) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (2 + 1))).isPreconnected
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range τ.continuous) Y
      {a} hY isClosed_singleton ((hc τ hτ).trans (insert_eq a Y ▸ union_comm {a} Y ▸ subset_rfl))
      (by rw [inter_singleton_eq_empty.2 ha, inter_empty]) with h | h
    · exact Or.inl h
    · exact Or.inr (ContinuousMap.ext fun t => h ⟨t, rfl⟩)
  let φ : C(Splx 1, A) → ℤ := fun σ => if σ = c₁ then 1 else 0
  have h0 : linearCombination ℤ (fun τ => linearCombination ℤ φ (sbdry A 1 (single τ 1)))
      (sbdry A 2 c) = 0 := by
    have he : (linearCombination ℤ fun τ => linearCombination ℤ φ (sbdry A 1 (single τ 1))) =
        linearCombination ℤ φ ∘ₗ sbdry A 1 := schain_hom_ext fun τ => by simp
    rw [he, LinearMap.comp_apply, sbdry_sbdry, map_zero]
  have hval : linearCombination ℤ φ (sbdry A 1 (single c₂ 1)) = 1 := by
    simp [sbdry_single, Fin.sum_univ_three, φ, c₁, c₂]
  intro τ hτ
  refine (hor τ hτ).resolve_right fun h => ?_
  subst h
  rw [linearCombination_apply, Finsupp.sum, Finset.sum_eq_single c₂] at h0
  · rw [hval, smul_eq_mul, mul_one] at h0
    exact Finsupp.mem_support_iff.1 hτ h0
  · intro σ hσ hne
    have hσY := (hor σ hσ).resolve_right hne
    have hne' : ∀ i : Fin 3, σ.comp (face 1 i) ≠ c₁ := fun i h =>
      ha (hσY ⟨face 1 i (stdSimplex.vertex 0), DFunLike.congr_fun h _⟩)
    simp [sbdry_single, φ, hne']
  · exact fun h => absurd hτ h

end TuraevViro.Superadditive
