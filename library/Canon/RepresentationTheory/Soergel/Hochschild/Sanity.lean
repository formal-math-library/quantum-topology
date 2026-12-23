import Canon.RepresentationTheory.Soergel.Hochschild

namespace HochschildSanity

open CategoryTheory MvPolynomial
open scoped TensorProduct

attribute [local instance] MvPolynomial.weightedGradedAlgebra

universe u

variable (k : Type u) [CommRing k]

/-- The grading of `k[x_1, …, x_n]` with every variable in degree two. -/
abbrev grading2 (n : ℕ) : ℤ → Submodule k (MvPolynomial (Fin n) k) :=
  weightedHomogeneousSubmodule k fun _ : Fin n => (2 : ℤ)

/-- `R = k[x_1, …, x_n]` as a graded bimodule over itself. -/
noncomputable abbrev rGr (n : ℕ) : GradedBimodule.{u, u} (grading2 k n) :=
  GradedBimodule.regular (grading2 k n)

/-- In negative degree the grading `deg x_i = 2` is zero. -/
theorem grading2_eq_bot (n : ℕ) {m : ℤ} (hm : m < 0) : grading2 k n m = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [Submodule.mem_bot]
  refine IsWeightedHomogeneous.eq_zero_of_no_monomials hp fun d hd => ?_
  rw [Finsupp.weight_eq_sum] at hd
  have : (0 : ℤ) ≤ ∑ i, d i • (2 : ℤ) :=
    Finset.sum_nonneg fun i _ => by positivity
  omega

end HochschildSanity

/-! ### The zero graded bimodule -/

namespace HochschildSanity

section Zero

open CategoryTheory Limits MvPolynomial

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The zero graded bimodule has a single element. -/
theorem subsingleton_zeroObj_bimod {k : Type} {R : Type} [CommRing k] [Ring R] [Algebra k R]
    (𝒜 : ℤ → Submodule k R) [GradedAlgebra 𝒜] :
    Subsingleton (GradedBimodule.zeroObj 𝒜 : GradedBimodule.{0, 0} 𝒜).bimod :=
  inferInstanceAs (Subsingleton PUnit)

/-- In the zero graded bimodule every element is homogeneous of every degree. -/
theorem mem_zeroObj_grading {k : Type} {R : Type} [CommRing k] [Ring R] [Algebra k R]
    (𝒜 : ℤ → Submodule k R) [GradedAlgebra 𝒜]
    (x : (GradedBimodule.zeroObj 𝒜 : GradedBimodule.{0, 0} 𝒜).bimod) (i : ℤ) :
    x ∈ (GradedBimodule.zeroObj 𝒜 : GradedBimodule.{0, 0} 𝒜).grading i :=
  AddSubgroup.mem_bot.2 (Subsingleton.elim (α := PUnit) _ _)

/-- The zero graded bimodule is terminal and initial: every graded bimodule has exactly one map
to it and exactly one map from it. -/
theorem unique_hom_zeroObj {k : Type} {R : Type} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (M : GradedBimodule.{0, 0} 𝒜) :
    Nonempty (Unique (M ⟶ GradedBimodule.zeroObj 𝒜)) ∧
      Nonempty (Unique (GradedBimodule.zeroObj 𝒜 ⟶ M)) :=
  ⟨(GradedBimodule.isZero_zeroObj 𝒜).unique_from M, (GradedBimodule.isZero_zeroObj 𝒜).unique_to M⟩

/-- A graded bimodule is isomorphic to the zero graded bimodule exactly when it has a single
element. -/
theorem nonempty_iso_zeroObj_iff {k : Type} {R : Type} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (M : GradedBimodule.{0, 0} 𝒜) :
    Nonempty (M ≅ GradedBimodule.zeroObj 𝒜) ↔ Subsingleton M.bimod := by
  constructor
  · rintro ⟨e⟩
    refine ⟨fun x y => ?_⟩
    have hx := congrArg (fun t : M ⟶ M => t.hom.hom x) e.hom_inv_id
    have hy := congrArg (fun t : M ⟶ M => t.hom.hom y) e.hom_inv_id
    have hxy : e.hom.hom.hom x = e.hom.hom.hom y := Subsingleton.elim (α := PUnit) _ _
    exact hx.symm.trans ((congrArg e.inv.hom.hom hxy).trans hy)
  · intro h
    have hM : IsZero M := by
      refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
      · exact GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun x => by
          rw [Subsingleton.elim x 0, map_zero, map_zero]))
      · exact GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun y =>
          Subsingleton.elim _ _))
    exact ⟨hM.iso (GradedBimodule.isZero_zeroObj 𝒜)⟩

/-- The regular bimodule `ℚ[x]` is not the zero graded bimodule, even up to isomorphism. -/
theorem isEmpty_iso_rGr_zeroObj :
    IsEmpty (rGr ℚ 1 ≅ GradedBimodule.zeroObj (grading2 ℚ 1)) := by
  refine ⟨fun e => ?_⟩
  have h := (nonempty_iso_zeroObj_iff (rGr ℚ 1)).1 ⟨e⟩
  exact zero_ne_one (α := MvPolynomial (Fin 1) ℚ) (Subsingleton.elim (α := (rGr ℚ 1).bimod) _ _)

/-- The zero graded bimodule is a unit for the direct sum: the first projection of `M × 0` is an
isomorphism. -/
theorem isIso_prodBicone_fst_zeroObj {k : Type} {R : Type} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (M : GradedBimodule.{0, 0} 𝒜) :
    IsIso (GradedBimodule.prodBicone M (GradedBimodule.zeroObj 𝒜)).fst :=
  ⟨⟨(GradedBimodule.prodBicone M (GradedBimodule.zeroObj 𝒜)).inl,
    GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun _ =>
      Prod.ext rfl (Subsingleton.elim (α := PUnit) _ _))),
    (GradedBimodule.prodBicone M (GradedBimodule.zeroObj 𝒜)).inl_fst⟩⟩

/-- The kernel of an identity map is the zero graded bimodule, up to isomorphism. -/
theorem nonempty_iso_kerObj_id_zeroObj {k : Type} {R : Type} [CommRing k] [Ring R]
    [Algebra k R] {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (M : GradedBimodule.{0, 0} 𝒜) :
    Nonempty (GradedBimodule.kerObj (𝟙 M) ≅ GradedBimodule.zeroObj 𝒜) :=
  (nonempty_iso_zeroObj_iff _).2
    ⟨fun a b => Subtype.ext ((LinearMap.mem_ker.1 a.2).trans (LinearMap.mem_ker.1 b.2).symm)⟩

end Zero

end HochschildSanity

/-! ### The functor to underlying bimodules -/

namespace HochschildSanity

section Forget

open CategoryTheory Limits MvPolynomial

attribute [local instance] MvPolynomial.weightedGradedAlgebra
  GradedBimodule.toBimod_preservesZeroMorphisms

/-- On elements, the image of a map of graded bimodules under the functor to underlying
bimodules is the map itself. -/
theorem toBimod_map_apply {k : Type} {R : Type} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] {M N : GradedBimodule.{0, 0} 𝒜} (f : M ⟶ N)
    (x : M.bimod) : ((GradedBimodule.toBimod 𝒜).map f).hom x = f.hom.hom x :=
  rfl

/-- The functor to underlying bimodules is faithful: a map of graded bimodules is determined by
its underlying bimodule map. -/
theorem toBimod_faithful {k : Type} {R : Type} [CommRing k] [Ring R] [Algebra k R]
    (𝒜 : ℤ → Submodule k R) [GradedAlgebra 𝒜] :
    (GradedBimodule.toBimod 𝒜 : GradedBimodule.{0, 0} 𝒜 ⥤ _).Faithful :=
  ⟨fun h => GradedBimodule.Hom.ext h⟩

/-- A map of graded bimodules is an isomorphism exactly when its underlying bimodule map is
one. -/
theorem isIso_toBimod_map_iff {k : Type} {R : Type} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] {M N : GradedBimodule.{0, 0} 𝒜} (f : M ⟶ N) :
    IsIso ((GradedBimodule.toBimod 𝒜).map f) ↔ IsIso f := by
  have := GradedBimodule.toBimod_reflectsIsomorphisms (𝒜 := 𝒜)
  exact ⟨fun _ => isIso_of_reflects_iso f (GradedBimodule.toBimod 𝒜), fun _ => inferInstance⟩

/-- The underlying bimodule of a graded bimodule is zero exactly when the graded bimodule is
the zero graded bimodule, up to isomorphism. -/
theorem isZero_toBimod_obj_iff {k : Type} {R : Type} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (M : GradedBimodule.{0, 0} 𝒜) :
    IsZero ((GradedBimodule.toBimod 𝒜).obj M) ↔ Nonempty (M ≅ GradedBimodule.zeroObj 𝒜) :=
  ModuleCat.isZero_iff_subsingleton.trans (nonempty_iso_zeroObj_iff M).symm

/-- The underlying bimodule map of the inclusion of the kernel of `f` has image the elements
that `f` sends to zero. -/
theorem mem_range_toBimod_map_kerι_iff {k : Type} {R : Type} [CommRing k] [Ring R]
    [Algebra k R] {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] {M N : GradedBimodule.{0, 0} 𝒜}
    (f : M ⟶ N) (x : M.bimod) :
    x ∈ LinearMap.range ((GradedBimodule.toBimod 𝒜).map (GradedBimodule.kerι f)).hom ↔
      f.hom.hom x = 0 :=
  ⟨fun ⟨y, hy⟩ => hy ▸ LinearMap.mem_ker.1 y.2, fun h => ⟨⟨x, LinearMap.mem_ker.2 h⟩, rfl⟩⟩

/-- The functor to underlying bimodules carries the direct sum of graded bimodules to a direct
sum of bimodules. -/
theorem nonempty_isBilimit_mapBinaryBicone_toBimod {k : Type} {R : Type} [CommRing k] [Ring R]
    [Algebra k R] {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (M N : GradedBimodule.{0, 0} 𝒜) :
    Nonempty ((GradedBimodule.toBimod 𝒜).mapBinaryBicone
      (GradedBimodule.prodBicone M N)).IsBilimit :=
  ⟨isBinaryBilimitOfTotal _ (ModuleCat.hom_ext (LinearMap.ext fun (x : M.bimod × N.bimod) =>
    Prod.ext (add_zero x.1) (zero_add x.2)))⟩

/-- The functor to underlying bimodules is not full: on `ℚ[x]`, with `x` of degree two,
multiplication by `x` is a bimodule map that no map of graded bimodules induces, since it
raises the degree. -/
theorem not_full_toBimod :
    ¬ (GradedBimodule.toBimod (grading2 ℚ 1) :
      GradedBimodule.{0, 0} (grading2 ℚ 1) ⥤ _).Full := by
  intro h
  let := instModuleTensorProductMop ℚ (MvPolynomial (Fin 1) ℚ)
  let m : (GradedBimodule.toBimod (grading2 ℚ 1)).obj (rGr ℚ 1) ⟶
      (GradedBimodule.toBimod (grading2 ℚ 1)).obj (rGr ℚ 1) :=
    ModuleCat.ofHom (((X 0 : MvPolynomial (Fin 1) ℚ) ⊗ₜ[ℚ]
      (1 : (MvPolynomial (Fin 1) ℚ)ᵐᵒᵖ)) • LinearMap.id)
  obtain ⟨g, hg⟩ := h.map_surjective m
  have h1 : (1 : MvPolynomial (Fin 1) ℚ) ∈ (rGr ℚ 1).grading 0 :=
    isWeightedHomogeneous_one ℚ fun _ : Fin 1 => (2 : ℤ)
  have h2 : g.hom.hom (1 : MvPolynomial (Fin 1) ℚ) ∈ (rGr ℚ 1).grading 0 := g.map_mem h1
  have h3 : g.hom.hom (1 : MvPolynomial (Fin 1) ℚ) = (X 0 : MvPolynomial (Fin 1) ℚ) := by
    have e := congrArg (fun t : (GradedBimodule.toBimod (grading2 ℚ 1)).obj (rGr ℚ 1) ⟶ _ =>
      t.hom (1 : MvPolynomial (Fin 1) ℚ)) hg
    refine e.trans ?_
    change (X 0 : MvPolynomial (Fin 1) ℚ) * ((1 : MvPolynomial (Fin 1) ℚ) * 1) = X 0
    rw [mul_one, mul_one]
  rw [h3] at h2
  have e2 : (2 : ℤ) = 0 :=
    (isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (2 : ℤ)) 0).inj_right (X_ne_zero 0) h2
  omega

/-- The functor to underlying bimodules forgets the grading: `ℚ[x]` and its shift `ℚ[x](2)` have
the same underlying bimodule and are not isomorphic as graded bimodules. -/
theorem toBimod_obj_shift_eq_and_isEmpty_iso :
    (GradedBimodule.toBimod (grading2 ℚ 1)).obj ((GradedBimodule.shift 2).obj (rGr ℚ 1)) =
        (GradedBimodule.toBimod (grading2 ℚ 1)).obj (rGr ℚ 1) ∧
      IsEmpty ((GradedBimodule.shift 2).obj (rGr ℚ 1) ≅ rGr ℚ 1) := by
  refine ⟨rfl, ⟨fun e => ?_⟩⟩
  have h1 : (1 : MvPolynomial (Fin 1) ℚ) ∈
      ((GradedBimodule.shift 2).obj (rGr ℚ 1)).grading (-2) := by
    change (1 : MvPolynomial (Fin 1) ℚ) ∈ grading2 ℚ 1 (-2 + 2)
    exact isWeightedHomogeneous_one ℚ fun _ : Fin 1 => (2 : ℤ)
  have key : ∀ p : MvPolynomial (Fin 1) ℚ, p ∈ grading2 ℚ 1 (-2) → p = 0 := fun p hp => by
    rw [grading2_eq_bot ℚ 1 (by norm_num)] at hp
    exact (Submodule.mem_bot ℚ).1 hp
  have h2 : e.hom.hom.hom (1 : MvPolynomial (Fin 1) ℚ) = 0 := key _ (e.hom.map_mem h1)
  have h3 := congrArg (fun t : (GradedBimodule.shift 2).obj (rGr ℚ 1) ⟶ _ =>
    t.hom.hom (1 : MvPolynomial (Fin 1) ℚ)) e.hom_inv_id
  have h4 : e.inv.hom.hom (e.hom.hom.hom (1 : MvPolynomial (Fin 1) ℚ)) =
      (1 : MvPolynomial (Fin 1) ℚ) := h3
  rw [h2, map_zero] at h4
  exact zero_ne_one (α := MvPolynomial (Fin 1) ℚ) h4

/-- Every bimodule endomorphism of the underlying bimodule of `ℚ[x]` is the action of an element
of `ℚ[x] ⊗ ℚ[x]ᵐᵒᵖ`: the underlying bimodule is `ℚ[x]` itself, which `1` generates. -/
theorem exists_forall_hom_eq_smul_of_toBimod_obj_rGr
    (φ : (GradedBimodule.toBimod (grading2 ℚ 1)).obj (rGr ℚ 1) ⟶
      (GradedBimodule.toBimod (grading2 ℚ 1)).obj (rGr ℚ 1)) :
    ∃ a : TensorProduct ℚ (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ)ᵐᵒᵖ,
      ∀ x, φ.hom x = a • x := by
  let := instModuleTensorProductMop ℚ (MvPolynomial (Fin 1) ℚ)
  let c : MvPolynomial (Fin 1) ℚ := φ.hom (1 : MvPolynomial (Fin 1) ℚ)
  refine ⟨c ⊗ₜ[ℚ] (1 : (MvPolynomial (Fin 1) ℚ)ᵐᵒᵖ), fun x => ?_⟩
  let y : MvPolynomial (Fin 1) ℚ := x
  have h := φ.hom.map_smul (y ⊗ₜ[ℚ] (1 : (MvPolynomial (Fin 1) ℚ)ᵐᵒᵖ))
    (1 : MvPolynomial (Fin 1) ℚ)
  have h1 : (y ⊗ₜ[ℚ] (1 : (MvPolynomial (Fin 1) ℚ)ᵐᵒᵖ)) • (1 : MvPolynomial (Fin 1) ℚ) = y := by
    change y * ((1 : MvPolynomial (Fin 1) ℚ) * 1) = y
    rw [mul_one, mul_one]
  have h2 : φ.hom x = y * (c * 1) := (congrArg φ.hom h1.symm).trans h
  refine h2.trans ?_
  change y * (c * 1) = c * (y * 1)
  ring

end Forget

end HochschildSanity

/-! ### The direct sum of two graded bimodules -/

namespace HochschildSanity

section Biproduct

open CategoryTheory Limits MvPolynomial

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The bicone on the direct sum of two graded bimodules is total: the two composites
projection-then-inclusion add up to the identity, as `(m, 0) + (0, n) = (m, n)`. -/
theorem prodBicone_total {k : Type} {R : Type} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (M N : GradedBimodule.{0, 0} 𝒜) :
    (GradedBimodule.prodBicone M N).fst ≫ (GradedBimodule.prodBicone M N).inl +
      (GradedBimodule.prodBicone M N).snd ≫ (GradedBimodule.prodBicone M N).inr =
        𝟙 (GradedBimodule.prodBicone M N).pt :=
  GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun (x : M.bimod × N.bimod) =>
    Prod.ext (add_zero x.1) (zero_add x.2)))

/-- The bicone on the direct sum is a biproduct of the two graded bimodules: it is both a
product cone and a coproduct cocone. -/
theorem nonempty_isBilimit_prodBicone {k : Type} {R : Type} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (M N : GradedBimodule.{0, 0} 𝒜) :
    Nonempty (GradedBimodule.prodBicone M N).IsBilimit :=
  ⟨isBinaryBilimitOfTotal _ (prodBicone_total M N)⟩

/-- An element of the direct sum is homogeneous of degree `i` exactly when both of its
projections are. -/
theorem mem_prodBicone_pt_grading_iff {k : Type} {R : Type} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (M N : GradedBimodule.{0, 0} 𝒜) (i : ℤ)
    (x : (GradedBimodule.prodBicone M N).pt.bimod) :
    x ∈ (GradedBimodule.prodBicone M N).pt.grading i ↔
      (GradedBimodule.prodBicone M N).fst.hom.hom x ∈ M.grading i ∧
        (GradedBimodule.prodBicone M N).snd.hom.hom x ∈ N.grading i :=
  AddSubgroup.mem_prod

/-- In the direct sum of two copies of `ℚ[x]`, with `x` of degree two, the inclusion of the
first summand sends `p` to `(p, 0)` and the second projection sends `(p, q)` to `q`. -/
theorem prodBicone_rGr_inl_snd_apply (p q : MvPolynomial (Fin 1) ℚ) :
    (GradedBimodule.prodBicone (rGr ℚ 1) (rGr ℚ 1)).inl.hom.hom p =
        (p, (0 : MvPolynomial (Fin 1) ℚ)) ∧
      (GradedBimodule.prodBicone (rGr ℚ 1) (rGr ℚ 1)).snd.hom.hom (p, q) = q :=
  ⟨rfl, rfl⟩

/-- In the direct sum of two copies of `ℚ[x]` the pair `(x, x)` is homogeneous of degree two. -/
theorem mem_prodBicone_rGr_grading_two :
    ((X 0, X 0) : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ) ∈
      (GradedBimodule.prodBicone (rGr ℚ 1) (rGr ℚ 1)).pt.grading 2 :=
  AddSubgroup.mem_prod.2 ⟨isWeightedHomogeneous_X ℚ _ 0, isWeightedHomogeneous_X ℚ _ 0⟩

/-- In the direct sum of two copies of `ℚ[x]` the pair `(x, 1)` is not homogeneous of any
degree: its entries have the degrees two and zero. -/
theorem not_mem_prodBicone_rGr_grading (i : ℤ) :
    ((X 0, 1) : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ) ∉
      (GradedBimodule.prodBicone (rGr ℚ 1) (rGr ℚ 1)).pt.grading i := by
  intro h
  obtain ⟨h1, h2⟩ := AddSubgroup.mem_prod.1 h
  have e1 : (2 : ℤ) = i :=
    (isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (2 : ℤ)) 0).inj_right (X_ne_zero 0) h1
  have e2 : (0 : ℤ) = i :=
    (isWeightedHomogeneous_one ℚ (fun _ : Fin 1 => (2 : ℤ))).inj_right one_ne_zero h2
  omega

/-- The direct sum of two copies of `ℚ[x]` is bigger than `ℚ[x]`: its first projection is not
an isomorphism, as it sends `(0, 1)` to zero. -/
theorem not_isIso_prodBicone_rGr_fst :
    ¬ IsIso (GradedBimodule.prodBicone (rGr ℚ 1) (rGr ℚ 1)).fst := by
  intro h
  have e := congrArg (fun t : (GradedBimodule.prodBicone (rGr ℚ 1) (rGr ℚ 1)).pt ⟶ _ =>
    t.hom.hom ((0, 1) : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ))
    (IsIso.hom_inv_id (GradedBimodule.prodBicone (rGr ℚ 1) (rGr ℚ 1)).fst)
  have e0 : (0 : (GradedBimodule.prodBicone (rGr ℚ 1) (rGr ℚ 1)).pt.bimod) =
      ((0, 1) : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ) :=
    (map_zero (inv (GradedBimodule.prodBicone (rGr ℚ 1) (rGr ℚ 1)).fst).hom.hom).symm.trans e
  exact zero_ne_one (α := MvPolynomial (Fin 1) ℚ) (congrArg Prod.snd e0)

end Biproduct

end HochschildSanity
