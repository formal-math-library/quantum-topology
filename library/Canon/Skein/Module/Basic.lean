import Canon.Skein.Link.Framed

noncomputable section

open LaurentPolynomial Set unitInterval
open scoped Manifold ContDiff

namespace RelativeFramedLink

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {γ₀ γ₁ : I → M}

def ribbonMap (L : RelativeFramedLink 𝓜 γ₀ γ₁) : (I × I) ⊕ (L.link.ι × Circle × I) → M :=
  Sum.elim (fun x => L.arc.toFun (FramedLink.band x.2, x.1, ⟨1 / 2, by norm_num, by norm_num⟩))
    L.link.ribbonMap

def bands (L : RelativeFramedLink 𝓜 γ₀ γ₁) :
    Set (Set ((I × I) ⊕ (L.link.ι × Circle × I)) × Set ((I × I) ⊕ (L.link.ι × Circle × I)) ×
      Set ((I × I) ⊕ (L.link.ι × Circle × I))) :=
  {b | ∃ a c : I, a < c ∧ b = (Sum.inl '' {x : I × I | a ≤ x.1 ∧ x.1 ≤ c},
    Sum.inl '' {x : I × I | x.1 = a}, Sum.inl '' {x : I × I | x.1 = c})} ∪
  {b | ∃ b' ∈ L.link.bands, b = (Sum.inr '' b'.1, Sum.inr '' b'.2.1, Sum.inr '' b'.2.2)}

end RelativeFramedLink

def RelativeFramedLink.coreSet {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {γ₀ γ₁ : I → M} (L : RelativeFramedLink 𝓜 γ₀ γ₁) : Set M :=
  {x | ∃ t, L.arc.toFun (⟨1 / 2, by norm_num, by norm_num⟩, t, ⟨1 / 2, by norm_num, by norm_num⟩) =
    x} ∪ L.link.coreSet

namespace Kauffman

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)
  (R : Type*) [CommRing R] (A : Rˣ)

abbrev skeinModule : Type _ :=
  Finsupp (FramedLinkClass M) R ⧸ Submodule.span R
    (Finsupp.mapRange (eval₂ (Int.castRingHom R) A) (map_zero _) '' skeinRelations M o)

variable (γ₀ γ₁ : I → M)

def relativeSkeinRelations : Set (RelativeFramedLinkClass 𝓜 γ₀ γ₁ →₀ R) :=
  {v | ∃ φ ∈ SkeinCube.orientedCharts o, ∃ K K₀ K₁ : RelativeFramedLink 𝓜 γ₀ γ₁,
    K₀.ribbon \ range φ = K.ribbon \ range φ ∧ K₁.ribbon \ range φ = K.ribbon \ range φ ∧
    φ ⁻¹' K.ribbon = crossingRibbon ∧ φ ⁻¹' K₀.ribbon = aSmoothingRibbon ∧
    φ ⁻¹' K₁.ribbon = bSmoothingRibbon ∧
    IsFibredRibbonTriple K.ribbonMap K.bands K₀.ribbonMap K₀.bands K₁.ribbonMap K₁.bands φ ∧
    v = .single (Quot.mk _ K) 1 - .single (Quot.mk _ K₀) ↑A - .single (Quot.mk _ K₁) ↑A⁻¹} ∪
  {v | ∃ φ ∈ SkeinCube.orientedCharts o, ∃ K K' : RelativeFramedLink 𝓜 γ₀ γ₁,
    Disjoint (range φ) K.ribbon ∧
    K'.ribbon = K.ribbon ∪ φ '' unknotRibbon ∧
    v = .single (Quot.mk _ K') 1 + .single (Quot.mk _ K) (↑(A ^ 2) + ↑(A⁻¹ ^ 2))}

abbrev relativeSkeinModule : Type _ :=
  (RelativeFramedLinkClass 𝓜 γ₀ γ₁ →₀ R) ⧸ Submodule.span R (relativeSkeinRelations M o R A γ₀ γ₁)

end Kauffman

def thickeningFlip (F : Type*) [TopologicalSpace F] : F × Icc (-1 : ℝ) 1 ≃ₜ F × Icc (-1 : ℝ) 1 where
  toFun p := (p.1, ⟨-(p.2 : ℝ), by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩)
  invFun p := (p.1, ⟨-(p.2 : ℝ), by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩)
  left_inv p := Prod.ext rfl (Subtype.ext (neg_neg _))
  right_inv p := Prod.ext rfl (Subtype.ext (neg_neg _))
  continuous_toFun := continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)
  continuous_invFun := continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)

namespace RelativeFramedLink

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {γ₀ γ₁ : I → M}

def mapReverse (e : M ≃ₜ M) (he : ∀ x, e x ∈ 𝓜.boundary M ↔ x ∈ 𝓜.boundary M)
    (h₀ : ∀ s, e (γ₁ s) = γ₀ s) (h₁ : ∀ s, e (γ₀ s) = γ₁ s) (L : RelativeFramedLink 𝓜 γ₀ γ₁) :
    RelativeFramedLink 𝓜 γ₀ γ₁ where
  arc :=
    { toFun := (e : C(M, M)).comp
        (L.arc.toFun.comp ⟨fun x => (x.1, σ x.2.1, x.2.2), by have := continuous_symm; fun_prop⟩)
      injective := e.injective.comp <| L.arc.injective.comp fun x y h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h2, h3⟩ := Prod.mk.inj h2
        exact Prod.ext h1 (Prod.ext (symm_bijective.injective h2) h3)
      start_mem := L.arc.start_mem
      finish_mem := L.arc.finish_mem
      toFun_zero s := by change e (L.arc.toFun (_, σ 0, _)) = _; rw [symm_zero, L.arc.toFun_one, h₀]
      toFun_one s := by change e (L.arc.toFun (_, σ 1, _)) = _; rw [symm_one, L.arc.toFun_zero, h₁]
      mem_interior s t h0 h1 := by
        have := L.arc.mem_interior s (σ t) (by rw [← symm_one]; exact symm_lt_symm.2 h1)
          (by rw [← symm_zero]; exact symm_lt_symm.2 h0)
        rw [← ModelWithCorners.compl_boundary] at this ⊢
        exact fun hb => this ((he _).1 hb) }
  link := ⟨L.link.ι, fun k => (e : C(M, M)).comp (L.link.toFun k),
    fun _ _ h => L.link.injective (e.injective h)⟩
  link_mem k x := by
    have := L.link_mem k x; rw [← ModelWithCorners.compl_boundary] at this ⊢
    exact fun hb => this ((he _).1 hb)
  disjoint k x y h := L.disjoint k x _ (e.injective h)

def classMapReverse (e : M ≃ₜ M) (he : ∀ x, e x ∈ 𝓜.boundary M ↔ x ∈ 𝓜.boundary M)
    (h₀ : ∀ s, e (γ₁ s) = γ₀ s) (h₁ : ∀ s, e (γ₀ s) = γ₁ s) :
    RelativeFramedLinkClass 𝓜 γ₀ γ₁ → RelativeFramedLinkClass 𝓜 γ₀ γ₁ :=
  Quot.map (mapReverse e he h₀ h₁) fun L L' ⟨φ, ⟨H⟩, hφ⟩ => by
    have hr : ∀ K, (mapReverse e he h₀ h₁ K).ribbon = e '' K.ribbon := fun K => by
      refine (congrArg₂ (· ∪ ·) ?_ ?_).trans (image_union _ _ _).symm <;> ext y <;> constructor
      · rintro ⟨s, t, rfl⟩; exact ⟨_, ⟨s, σ t, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨s, t, rfl⟩, rfl⟩
        exact ⟨s, σ t, by change e (K.arc.toFun (_, σ (σ t), _)) = _; rw [symm_symm]⟩
      · rintro ⟨k, θ, s, rfl⟩; exact ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩; exact ⟨k, θ, s, rfl⟩
    refine ⟨(e : C(M, M)).comp (φ.comp (e.symm : C(M, M))),
      ⟨⟨⟨⟨fun p => e (H (p.1, e.symm p.2)), e.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩,
        fun x => ?_, fun x => ?_⟩, fun t => ?_⟩⟩, ?_⟩
    · change e (H (0, e.symm x)) = x; rw [H.apply_zero]; exact e.apply_symm_apply x
    · change e (H (1, e.symm x)) = e (φ (e.symm x)); rw [H.apply_one]
    · obtain ⟨⟨f, hf⟩, hfix⟩ := H.prop' t
      refine ⟨⟨e.symm.trans (f.trans e), funext fun x => congrArg e (congrFun hf (e.symm x))⟩,
        fun x hx => (congrArg e (hfix _ ((he _).1
          (by simpa only [Homeomorph.apply_symm_apply] using hx)))).trans
          (by simp only [Homeomorph.apply_symm_apply])⟩
    · rw [hr, hr, ← hφ, image_image, image_image]
      exact congrArg (· '' _) (funext fun x => congrArg (e ∘ φ) (e.symm_apply_apply x))

end RelativeFramedLink

namespace Kauffman

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (𝓝 : ModelWithCorners ℝ E' H') (F : Type*) [TopologicalSpace F] [ChartedSpace H' F]
  (R : Type*) [CommRing R] {γ₀ γ₁ : I → F × Icc (-1 : ℝ) 1}
  (hγ : ∀ s, thickeningFlip F (γ₀ s) = γ₁ s) (τ₀ : R →+* R)

def timeReversalFree : (RelativeFramedLinkClass (𝓝.prod (𝓡∂ 1)) γ₀ γ₁ →₀ R) →ₛₗ[τ₀]
    (RelativeFramedLinkClass (𝓝.prod (𝓡∂ 1)) γ₀ γ₁ →₀ R) :=
  have e1 (w : Icc (-1 : ℝ) 1) :
      w ∈ (𝓡∂ 1).boundary (Icc (-1 : ℝ) 1) ↔ (w : ℝ) = -1 ∨ (w : ℝ) = 1 := by
    rw [boundary_Icc]; exact or_congr Subtype.ext_iff Subtype.ext_iff
  have key (u v : Icc (-1 : ℝ) 1) (h : (u : ℝ) = -v) :
      u ∈ (𝓡∂ 1).boundary (Icc (-1 : ℝ) 1) ↔ v ∈ (𝓡∂ 1).boundary (Icc (-1 : ℝ) 1) := by
    rw [e1, e1, h]
    constructor <;> rintro (h' | h') <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  have hb (x : F × Icc (-1 : ℝ) 1) : thickeningFlip F x ∈ (𝓝.prod (𝓡∂ 1)).boundary _ ↔
      x ∈ (𝓝.prod (𝓡∂ 1)).boundary (F × Icc (-1 : ℝ) 1) := by
    rw [ModelWithCorners.boundary_prod]
    exact or_congr (and_congr Iff.rfl (key _ _ rfl)) Iff.rfl
  have h₀ (s : I) : thickeningFlip F (γ₁ s) = γ₀ s := by
    rw [← hγ s]; exact Prod.ext rfl (Subtype.ext (neg_neg _))
  { toFun := fun x => (x.mapDomain (RelativeFramedLink.classMapReverse _ hb h₀ hγ)).mapRange τ₀
      τ₀.map_zero
    map_add' := fun x y => by
      rw [Finsupp.mapDomain_add]; exact Finsupp.mapRange_add (map_add τ₀) _ _
    map_smul' := fun r x => by
      ext a
      simp only [Finsupp.mapDomain_smul, Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, map_mul] }

end Kauffman
