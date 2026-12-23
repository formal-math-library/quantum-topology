import Canon.RepresentationTheory.GeometricLanglands.TameLocalSystem
import Canon.AlgebraicGeometry.FundamentalGroup.Arithmetic.Sanity
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

universe u

open CategoryTheory Opposite TensorProduct

namespace AlgebraicGeometry.IsGeometricLanglandsSetting

variable {k : Type u} [Field k] {H Hv : Type u} [CommRing H] [HopfAlgebra k H] [CommRing Hv]
  [HopfAlgebra k Hv] {ι Λ Λv : Type*} [Finite ι] [AddCommGroup Λ] [AddCommGroup Λv]
  [Module.Finite ℤ Λ] [Module.Finite ℤ Λv] {X : Over (Spec (.of k))}
  {G : HopfAlgebra.SplitReductiveGroup k H ι Λ Λv}
  {Gv : HopfAlgebra.SplitReductiveGroup k Hv ι Λv Λ}

/-- The curve of a geometric Langlands setting is nonempty (the empty scheme is not a curve).
Catches a setting that drops connectedness and so accepts the empty scheme.
Catalogue: rt-not-standing-players-k-x-g. -/
theorem nonempty_curve (h : IsGeometricLanglandsSetting k X G Gv) : Nonempty X.left :=
  h.connectedSpace.toNonempty

/-- The roots of `Ǧ` are the coroots of `G`.
Catches a setting in which `Ǧ` is not tied to `G` by duality of root data.
Catalogue: rt-not-standing-players-k-x-g. -/
theorem roots_dual (h : IsGeometricLanglandsSetting k X G Gv) : Gv.roots = G.coroots := by
  rw [HopfAlgebra.SplitReductiveGroup.roots, h.rootDatum_dual]
  rfl

/-- `-1` has a square root in `k` (algebraic closedness).
Catches a setting that drops algebraic closedness of `k`.
Catalogue: rt-not-standing-players-k-x-g. -/
theorem exists_sq_eq_neg_one (h : IsGeometricLanglandsSetting k X G Gv) : ∃ z : k, z ^ 2 = -1 :=
  haveI := h.isAlgClosed
  IsAlgClosed.exists_pow_nat_eq (-1 : k) two_pos

/-- `2 ≠ 0` in `k` (characteristic zero).
Catches a setting that drops characteristic zero.
Catalogue: rt-not-standing-players-k-x-g. -/
theorem two_ne_zero' (h : IsGeometricLanglandsSetting k X G Gv) : (2 : k) ≠ 0 :=
  haveI := h.charZero
  two_ne_zero

end AlgebraicGeometry.IsGeometricLanglandsSetting

namespace AlgebraicGeometry.Scheme.EtaleFundamentalGroup

/-- Complex conjugation acts nontrivially on `π₁(Spec ℝ, Spec ℂ)`: it moves the point
`𝟙 : Spec ℂ → Spec ℂ` of the fibre of the finite étale cover `Spec ℂ → Spec ℝ`.
Catches a Galois action that is trivial on fibres.
Catalogue: rt-con-tame-fundamental-group-quotients-g-m-0-infinity-comparison-m. -/
theorem ofTraitGalois_conjAe_ne_one :
    ofTraitGalois (K := ℝ) (Ks := ℂ) (𝟙 (Spec (.of ℝ))) Complex.conjAe ≠ 1 := by
  have : Algebra.Etale ℝ ℂ :=
    { formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
      finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  have hf : (@IsFinite ⊓ @Etale : MorphismProperty Scheme.{0})
      (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
    refine ⟨?_, ?_⟩
    · rw [IsFinite.SpecMap_iff]
      exact RingHom.finite_algebraMap.mpr inferInstance
    · rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      exact RingHom.etale_algebraMap.mpr inferInstance
  let Y : (Spec (.of ℝ)).FiniteEtale := MorphismProperty.Over.mk ⊤ _ hf
  let y : (FiniteEtale.fiberFunctor
      ⟨ℂ, Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) ≫ 𝟙 _⟩).obj Y :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.comp_id _).symm)
  intro h
  have h1 : Spec.map (CommRingCat.ofHom (Complex.conjAe : ℂ →+* ℂ)) ≫ 𝟙 _ = 𝟙 (Spec (.of ℂ)) :=
    congrArg (fun σ : EtaleFundamentalGroup _ _ => (σ.hom.app Y y).left) h
  have h2 : CommRingCat.ofHom (Complex.conjAe : ℂ →+* ℂ) = 𝟙 (CommRingCat.of ℂ) :=
    Spec.map_injective ((Category.comp_id _).symm.trans (h1.trans (Spec.map_id _).symm))
  have h3 := congrArg (fun g : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => g.hom Complex.I) h2
  have h4 : (-Complex.I : ℂ) = Complex.I := by
    simpa only [ConcreteCategory.hom_ofHom, RingHom.coe_coe, Complex.conjAe_coe, Complex.conj_I,
      CommRingCat.hom_id, RingHom.id_apply] using h3
  have h5 := congrArg Complex.im h4
  norm_num at h5

variable {U : Scheme.{u}}

/-- With no condition on the covers, restriction is injective: `π₁^⊤ = π₁`.
Catches a restriction map that forgets the action.
Catalogue: rt-con-tame-fundamental-group-quotients-g-m-0-infinity-comparison-m. -/
theorem toRestricted_top_injective (x : U.GeometricPoint) :
    Function.Injective (toRestricted (⊤ : ObjectProperty U.FiniteEtale) x) := by
  intro σ τ h
  exact Iso.ext (NatTrans.ext (funext fun Y =>
    congrArg (fun ρ : Aut ((⊤ : ObjectProperty U.FiniteEtale).ι ⋙ FiniteEtale.fiberFunctor x) =>
      ρ.hom.app ⟨Y, trivial⟩) h))

/-- Restricted functoriality along `f` is `EtaleFundamentalGroup.map` followed by restriction: the
square `π₁(X) → π₁(S)`, `π₁^{P'}(X) → π₁^P(S)` commutes.
Catches a restricted functoriality map that forgets the action.
Catalogue: rt-con-tame-fundamental-group-quotients-g-m-0-infinity-comparison-m. -/
theorem mapRestricted_toRestricted {X S : Scheme.{u}} (f : X ⟶ S) (x : X.GeometricPoint)
    (P : ObjectProperty S.FiniteEtale) (P' : ObjectProperty X.FiniteEtale) (h)
    (σ : EtaleFundamentalGroup X x) :
    mapRestricted f x P P' h (toRestricted P' x σ) = toRestricted P (x.map f) (map f x σ) := by
  apply Iso.ext
  ext Y y
  rfl

/-- Along `𝟙 (Spec ℝ)` with `P = P' = ⊤`, restricted functoriality sends the restriction of complex
conjugation to a nontrivial element of `π₁^⊤(Spec ℝ, Spec ℂ)`: it does not forget the action.
Catches a restricted functoriality map that forgets the action.
Catalogue: rt-con-tame-fundamental-group-quotients-g-m-0-infinity-comparison-m. -/
theorem mapRestricted_conjAe_ne_one :
    mapRestricted (𝟙 (Spec (.of ℝ)))
        ⟨ℂ, Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) ≫ 𝟙 _⟩ ⊤ ⊤ (fun _ _ => trivial)
      (toRestricted ⊤ _ (ofTraitGalois (𝟙 (Spec (.of ℝ))) Complex.conjAe)) ≠ 1 := by
  rw [mapRestricted_toRestricted, Ne, ← map_one (toRestricted ⊤ _),
    (toRestricted_top_injective _).eq_iff, ← map_one (map (𝟙 _) _),
    (AlgebraicGeometry.Sanity.etaleFundamentalGroup_map_id_injective _).eq_iff]
  exact ofTraitGalois_conjAe_ne_one

variable {K Ks : Type u} [Field K] [Field Ks] [Algebra K Ks] [IsSepClosed Ks]
  (A : Type u) [CommRing A] [HenselianLocalRing A] [Algebra A K] [Algebra A Ks]
  [IsScalarTower A K Ks] [IsSepClosure K Ks]

/-- The wild inertia `Gal(Ks/K^tame)` (a normal core) acts trivially on `π₁^P` for every class
`P` of covers tame along `ξ`, e.g. `π₁(G_m)^{tame,0,∞}`; so `ζ^{0,∞}` is defined on it.
Catches tameness tested against the wrong subgroup, e.g. the inertia `Gal(Ks/K^ur)`.
Catalogue: rt-con-tame-fundamental-group-quotients-g-m-0-infinity-comparison-m. -/
theorem normalCore_le_ker_isTameAlong (ξ : Spec (.of K) ⟶ U) (Q : ObjectProperty U.FiniteEtale) :
    HenselianLocalRing.wildInertiaGroup A K Ks ≤
      ((toRestricted (IsTameAlong Ks A ξ ⊓ Q) _).comp (ofTraitGalois ξ)).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  apply Iso.ext
  ext Y y
  exact Y.2.1 σ hσ y

/-- The trivial cover `𝟙 U` is tame along every trait (its fibres are points).
Catches a tameness condition that no cover satisfies, or that is not about the fibre at `ξ̄`.
Catalogue: rt-con-tame-fundamental-group-quotients-g-m-0-infinity-comparison-m. -/
theorem isTameAlong_id (ξ : Spec (.of K) ⟶ U) :
    IsTameAlong Ks A ξ (MorphismProperty.Over.mk ⊤ (𝟙 U) ⟨inferInstance, inferInstance⟩) := by
  intro σ _ y
  exact Over.mkIdTerminal.hom_ext _ _

/-- `ζ^{0,∞}` sends the class of `σ` to the restriction of its action: the triangle with `ζ^∞`
commutes.
Catches a comparison map not induced by the Galois action.
Catalogue: rt-con-tame-fundamental-group-quotients-g-m-0-infinity-comparison-m. -/
theorem ofTameGalois_mk (ξ : Spec (.of K) ⟶ U) (P : ObjectProperty U.FiniteEtale) (h)
    (σ : Ks ≃ₐ[K] Ks) :
    ofTameGalois A ξ P h (QuotientGroup.mk σ) = toRestricted P _ (ofTraitGalois ξ σ) :=
  QuotientGroup.lift_mk _ _ _

private instance isSepClosure_real_complex : IsSepClosure ℝ ℂ :=
  haveI : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, inferInstance⟩
  inferInstance

/-- For `ℝ ⊂ ℂ` (`A = ℝ`, whose wild inertia is trivial) and `P = ⊤`, `ζ^{0,∞}` is defined and
sends the class of complex conjugation to a nontrivial element of `π₁^⊤(Spec ℝ, Spec ℂ)`.
Catches a comparison map not induced by the Galois action.
Catalogue: rt-con-tame-fundamental-group-quotients-g-m-0-infinity-comparison-m. -/
theorem ofTameGalois_conjAe_ne_one :
    ∃ h, ofTameGalois ℝ (𝟙 (Spec (.of ℝ))) ⊤ h (QuotientGroup.mk Complex.conjAe) ≠ 1 := by
  refine ⟨fun σ hσ => ?_, ?_⟩
  · unfold HenselianLocalRing.wildInertiaGroup at hσ
    obtain ⟨h1, -⟩ := Subgroup.normalCore_le _ hσ
    obtain ⟨m, hm, e⟩ := h1 ⟨Complex.I, Algebra.IsIntegral.isIntegral _⟩
      (fun h => Complex.I_ne_zero (congrArg Subtype.val h))
    obtain ⟨n, hn⟩ := hm
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot, Ideal.mem_bot] at hn
    rw [eq_zero_of_pow_eq_zero hn, add_zero, mul_one] at e
    have hI : σ Complex.I = Complex.I := congrArg Subtype.val e
    have h1 : σ = 1 := AlgEquiv.ext fun z => congrArg (fun g : ℂ →ₐ[ℝ] ℂ => g z)
      (Complex.algHom_ext (f := (σ : ℂ →ₐ[ℝ] ℂ)) (g := AlgHom.id ℝ ℂ) hI)
    rw [h1]
    exact one_mem _
  · intro h
    rw [ofTameGalois, QuotientGroup.lift_mk, MonoidHom.comp_apply] at h
    exact ofTraitGalois_conjAe_ne_one
      (toRestricted_top_injective _ (h.trans (map_one _).symm))

end AlgebraicGeometry.Scheme.EtaleFundamentalGroup

namespace SphericalVariety

/-- Two colors of even type with the same valuation count twice in `C_X` (as for `G_m\PGL₂`).
Catches a `C_X` that forgets multiplicities.
Catalogue: rt-not-multiset-c-x-colors-even-sphere-type-w-x-saturation-d-x-maxi. -/
theorem card_evenSphereColors_const :
    Multiset.card (evenSphereColors (fun _ : Fin 2 => (1 : ℤ)) (fun _ => True)) = 2 := by
  simp only [evenSphereColors, Finset.filter_true, Multiset.map_const', Finset.card_val,
    Finset.card_univ, Fintype.card_fin, Multiset.replicate_succ, Multiset.replicate_zero,
    Multiset.cons_zero, Multiset.card_cons, Multiset.card_singleton, Nat.reduceAdd]

/-- A color not of even sphere type does not enter `C_X`.
Catches a `C_X` that does not filter by sphere type.
Catalogue: rt-not-multiset-c-x-colors-even-sphere-type-w-x-saturation-d-x-maxi. -/
theorem evenSphereColors_odd {N : Type*} [AddCommGroup N] (c : N) :
    evenSphereColors (fun _ : Fin 1 => c) (fun _ => False) = 0 := by
  simp only [evenSphereColors, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.filter_false, Finset.empty_val, Multiset.map_zero]

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) (b : P.Base)

/-- Adding a positive coroot goes up in the coroot ordering.
Catches the ordering with the sign flipped.
Catalogue: rt-not-multiset-c-x-colors-even-sphere-type-w-x-saturation-d-x-maxi. -/
theorem corootLE_add_coroot (v : N) {i : ι} (hi : b.IsPos i) :
    CorootLE P b v (v + P.coroot i) := by
  simp only [CorootLE, add_sub_cancel_left]
  exact AddSubmonoid.subset_closure ⟨i, hi, rfl⟩

/-- The coroot ordering is reflexive (`v - v = 0` is the empty combination of coroots).
Catches a strict ordering, or one with no elements below a given one.
Catalogue: rt-not-multiset-c-x-colors-even-sphere-type-w-x-saturation-d-x-maxi. -/
theorem corootLE_refl (v : N) : CorootLE P b v v := by
  simp only [CorootLE, sub_self]
  exact zero_mem _

/-- Elements of `D_X` are dominant.
Catches a `D_X` taking all `W_X`-translates, not only the dominant ones.
Catalogue: rt-not-multiset-c-x-colors-even-sphere-type-w-x-saturation-d-x-maxi. -/
theorem dominant_of_mem_dominantTranslates {C : Multiset N} {v : N}
    (hv : v ∈ dominantTranslates P b C) : ∀ i ∈ b.support, 0 ≤ P.root' i v :=
  hv.1

/-- A dominant element of `C_X` lies in `D_X` (the identity of `W_X` is allowed).
Catches a `D_X` that omits the identity translate or reshapes the membership condition.
Catalogue: rt-not-multiset-c-x-colors-even-sphere-type-w-x-saturation-d-x-maxi. -/
theorem mem_dominantTranslates {C : Multiset N} {c : N} (hc : c ∈ C)
    (hd : ∀ i ∈ b.support, 0 ≤ P.root' i c) : c ∈ dominantTranslates P b C :=
  ⟨hd, c, hc, 1, Subgroup.one_mem _, rfl⟩

/-- A dominant coreflection `s_i c` of an element `c ∈ C_X` lies in `D_X`: a nontrivial
`W_X`-translate enters `D_X`.
Catches a `D_X` that drops the `W_X`-translation, keeping only the dominant elements of `C_X`.
Catalogue: rt-not-multiset-c-x-colors-even-sphere-type-w-x-saturation-d-x-maxi. -/
theorem coreflection_mem_dominantTranslates {C : Multiset N} {c : N} (hc : c ∈ C) (i : ι)
    (hd : ∀ j ∈ b.support, 0 ≤ P.root' j (P.coreflection i c)) :
    P.coreflection i c ∈ dominantTranslates P b C :=
  ⟨hd, c, hc, P.coreflection i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩

/-- If `v + α̌` (`α̌` a positive coroot) lies in `S`, then `v` is not maximal in `S`.
Catches `D_X^max` taking minimal instead of maximal elements.
Catalogue: rt-not-multiset-c-x-colors-even-sphere-type-w-x-saturation-d-x-maxi. -/
theorem not_mem_corootMaximal {S : Set N} {v : N} {i : ι} (hi : b.IsPos i)
    (hv' : v + P.coroot i ∈ S) : v ∉ corootMaximal P b S := by
  rintro ⟨-, hmax⟩
  have := hmax _ hv' (corootLE_add_coroot P b v hi)
  exact P.ne_zero' i (by simpa only [add_eq_left] using this)

/-- A single element is maximal in its singleton: `D_X^max = D_X` when `D_X = {v}`.
Catches a `D_X^max` that is not a subset of maxima of `S`, or that drops the maximal elements.
Catalogue: rt-not-multiset-c-x-colors-even-sphere-type-w-x-saturation-d-x-maxi. -/
theorem corootMaximal_singleton (v : N) : corootMaximal P b {v} = {v} := by
  ext w
  simp only [corootMaximal, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
  exact ⟨And.left, fun hw => ⟨hw, fun _ => hw.symm⟩⟩

end SphericalVariety
