import Canon.Skein.Stated.RefinedTrace

noncomputable section

open Set unitInterval ArcMarkedSurface Kauffman CombinatorialTriangulation
open scoped Manifold TensorProduct

namespace RefinedTraceSanity

section Stated

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)} {R : Type*} [CommRing R]
  {ω : Rˣ}

/-- Stacking `L₁` above `L₂` multiplies their classes: `[L₁][L₂] = [L₁L₂]` in `S_A(Σ)`.
Catalogue: qt-con-product-on-ss-s-by-stacking. -/
theorem of_mul_of_of_isStack {L₁ L₂ L : S.StatedTangle} (h : L₁.IsStack L₂ L) :
    StatedSkeinAlgebra.of S o R ω L₁ * StatedSkeinAlgebra.of S o R ω L₂ =
      StatedSkeinAlgebra.of S o R ω L := by
  simp only [StatedSkeinAlgebra.of, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨L₁, L₂, L, h.1, h.2, rfl, rfl⟩)

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- In `L₁L₂` every point strictly below the level `Σ × {0}` comes from `L₂`: `L₁` is on top.
Catalogue: qt-con-product-on-ss-s-by-stacking. -/
theorem isStack_lower {L₁ L₂ L : S.StatedTangle} (h : L₁.IsStack L₂ L) {y : F × Icc (-1 : ℝ) 1}
    (hy : y ∈ L.ribbon) (h0 : (y.2 : ℝ) < 0) : y ∈ thickeningHalf F false '' L₂.ribbon := by
  rw [h.1] at hy
  rcases hy with ⟨x, -, rfl⟩ | hy
  · simp only [thickeningHalf, if_true] at h0
    linarith [x.2.2.1]
  · exact hy

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- The state of an end of the upper factor is carried to the stacked tangle.
Catalogue: qt-con-product-on-ss-s-by-stacking. -/
theorem isStack_hasState_top {L₁ L₂ L : S.StatedTangle} (h : L₁.IsStack L₂ L)
    {w : F × Icc (-1 : ℝ) 1} {v : ℤˣ} (hw : L₁.HasState w v) :
    L.HasState (thickeningHalf F true w) v :=
  (h.2 _ v).2 (Or.inl ⟨w, rfl, hw⟩)

/-- The bilinear stacking product of `[L₁]` and `[L₂]` is `[L₁L₂]`, `L₁` on top.
Catalogue: qt-con-product-on-ss-s-by-stacking. -/
theorem stackingProduct_of_of {L₁ L₂ L : S.StatedTangle} (h : L₁.IsStack L₂ L) :
    StatedSkeinAlgebra.stackingProduct S o R ω (StatedSkeinAlgebra.of S o R ω L₁)
      (StatedSkeinAlgebra.of S o R ω L₂) = StatedSkeinAlgebra.of S o R ω L := by
  rw [StatedSkeinAlgebra.stackingProduct, LinearMap.mul_apply']
  exact of_mul_of_of_isStack h

/-- The empty tangle is a left unit for the stacking product.
Catalogue: qt-con-product-on-ss-s-by-stacking. -/
theorem stackingProduct_empty {L₀ : S.StatedTangle} (h : L₀.ribbon = ∅)
    (x : StatedSkeinAlgebra S o R ω) :
    StatedSkeinAlgebra.stackingProduct S o R ω (StatedSkeinAlgebra.of S o R ω L₀) x = x := by
  have h₁ : StatedSkeinAlgebra.of S o R ω L₀ = 1 := by
    rw [StatedSkeinAlgebra.of, ← map_one (RingQuot.mkAlgHom R (statedStackRel S o R ω))]
    exact RingQuot.mkAlgHom_rel R (Or.inr (Or.inl ⟨L₀, h, rfl, rfl⟩))
  rw [StatedSkeinAlgebra.stackingProduct, LinearMap.mul_apply', h₁, one_mul]

/-- On the basis tensor `⊗_x v_{s(x)}` the state tensor map takes the value `τ[K, s]`.
Catalogue: qt-con-states-as-tensor-factors-and-the-quantum-trace-as-a-contract. -/
theorem stateTensor_tprod_single {M : Type*} [AddCommGroup M] [Module R M]
    (τ : StatedSkeinAlgebra S o R ω →ₗ[R] M) (K : S.Tangle) (s : K.κ × Bool → ℤˣ) :
    stateTensor S o R ω τ K (⨂ₜ[R] x, Pi.single (s x) 1) =
      τ (StatedSkeinAlgebra.of S o R ω ⟨K, fun a e => s (a, e)⟩) := by
  have := (Basis.piTensorProduct fun _ : K.κ × Bool => Pi.basisFun R ℤˣ).constr_basis R
    (fun s : K.κ × Bool → ℤˣ => τ (StatedSkeinAlgebra.of S o R ω ⟨K, fun a e => s (a, e)⟩)) s
  rw [stateTensor]
  simpa only [Basis.piTensorProduct_apply, Pi.basisFun_apply] using this

open Classical in
/-- Contraction: on a pure tensor `⊗_x w_x` the value is `∑_s (∏_x w_x(s x)) τ[K, s]`, each
`V_x` identified with its dual through the basis `v_±`.
Catalogue: qt-con-states-as-tensor-factors-and-the-quantum-trace-as-a-contract. -/
theorem stateTensor_tprod {M : Type*} [AddCommGroup M] [Module R M]
    (τ : StatedSkeinAlgebra S o R ω →ₗ[R] M) (K : S.Tangle) (w : K.κ × Bool → ℤˣ → R) :
    stateTensor S o R ω τ K (⨂ₜ[R] x, w x) = ∑ s : K.κ × Bool → ℤˣ,
      (∏ x, w x (s x)) • τ (StatedSkeinAlgebra.of S o R ω ⟨K, fun a e => s (a, e)⟩) := by
  rw [stateTensor, Module.Basis.constr_apply_fintype]
  simp only [Module.Basis.equivFun_apply, Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr]

/-- Degenerate case: for a closed link `K` (no arcs, so no ends) the tensor power is `R` and the
state tensor map is `1 ↦ τ[K, ∅]`.
Catalogue: qt-con-states-as-tensor-factors-and-the-quantum-trace-as-a-contract. -/
theorem stateTensor_tprod_of_isEmpty {M : Type*} [AddCommGroup M] [Module R M]
    (τ : StatedSkeinAlgebra S o R ω →ₗ[R] M) (K : S.Tangle) [IsEmpty K.κ]
    (w : K.κ × Bool → ℤˣ → R) :
    stateTensor S o R ω τ K (PiTensorProduct.tprod R w) =
      τ (StatedSkeinAlgebra.of S o R ω ⟨K, fun a => isEmptyElim a⟩) := by
  have hw : w = fun x => Pi.single (isEmptyElim x.1 : ℤˣ) 1 := funext fun x => isEmptyElim x.1
  subst hw
  rw [stateTensor_tprod_single]
  congr 3
  funext a
  exact isEmptyElim a

end Stated

section FramedLinkAlgebra

variable {G : Type*} [TopologicalSpace G] {R : Type*} [CommRing R]

/-- `[L₁][L₂] = [L]` in `K(G)` for `L₁` above the level `0`, `L₂` below it, `L` their union.
Catalogue: qt-def-framed-link-algebra. -/
theorem framedLinkAlgebra_of_mul_of {L₁ L₂ L : FramedLink (G × Ioo (-1 : ℝ) 1)}
    (h₁ : ∀ p ∈ L₁.ribbon, 0 < (p.2 : ℝ)) (h₂ : ∀ p ∈ L₂.ribbon, (p.2 : ℝ) < 0)
    (h : L.ribbon = L₁.ribbon ∪ L₂.ribbon) :
    FramedLinkAlgebra.of G R L₁ * FramedLinkAlgebra.of G R L₂ = FramedLinkAlgebra.of G R L := by
  simp only [FramedLinkAlgebra.of, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨L₁, L₂, L, h₁, h₂, h, rfl, rfl⟩)

/-- The empty link is the unit of `K(G)`.
Catalogue: qt-def-framed-link-algebra. -/
theorem framedLinkAlgebra_of_empty {L : FramedLink (G × Ioo (-1 : ℝ) 1)} (h : L.ribbon = ∅) :
    FramedLinkAlgebra.of G R L = 1 := by
  rw [FramedLinkAlgebra.of, ← map_one (RingQuot.mkAlgHom R _)]
  exact RingQuot.mkAlgHom_rel R (Or.inr ⟨L, h, rfl, rfl⟩)

/-- `K(G)` carries the augmentation sending every link to `1`, so it is not the zero ring over a
nonzero `R`. The Kauffman relation `[L] = A[L₀] + A⁻¹[L_∞]` is not respected by it for generic `A`.
Catalogue: qt-def-framed-link-algebra. -/
theorem exists_augmentation :
    ∃ ε : FramedLinkAlgebra G R →ₐ[R] R, ∀ L, ε (FramedLinkAlgebra.of G R L) = 1 := by
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun _ => 1, ?_⟩, fun L => ?_⟩
  · rintro x y (⟨L₁, L₂, L, -, -, -, rfl, rfl⟩ | ⟨L, -, rfl, rfl⟩) <;> simp
  · rw [FramedLinkAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `K(G)` maps onto the Kauffman bracket skein algebra `K_A(G)`: `[L] ↦ [L]`.
Catalogue: qt-def-framed-link-algebra. -/
theorem exists_toSkeinAlgebra {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} [ChartedSpace H G] [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) G] [SecondCountableTopology G]
    [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod 𝓘(ℝ, ℝ)) (G × Ioo (-1 : ℝ) 1)) (A : Rˣ) :
    ∃ q : FramedLinkAlgebra G R →ₐ[R] SkeinAlgebra G o R A,
      ∀ L, q (FramedLinkAlgebra.of G R L) = SkeinAlgebra.of G o R A L := by
  refine ⟨RingQuot.liftAlgHom R ⟨RingQuot.mkAlgHom R (stackRel G o R A), ?_⟩, fun L => ?_⟩
  · rintro x y (h | h)
    · exact RingQuot.mkAlgHom_rel R (Or.inl h)
    · exact RingQuot.mkAlgHom_rel R (Or.inr (Or.inl h))
  · rw [FramedLinkAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply, SkeinAlgebra.of]

end FramedLinkAlgebra

end RefinedTraceSanity

namespace RefinedTraceSanity

/-- Stacking on the square `[-1,1]²` (any edges): a nonempty `L₁` stacked above the empty tangle
gives a tangle lying strictly above the level `Σ × {0}`. Witness: `L₁` the annulus
`(θ, s, u) ↦ ((1 + s)/4 · θ, (2u - 1)/8)` (`θ ∈ S¹ ⊂ ℂ` read in coordinates), `L` its squeeze
`thickeningHalf true`. Fails if `IsStack` put `L₁` below.
Catalogue: qt-con-product-on-ss-s-by-stacking. -/
theorem isStack_square_above :
    ∀ S : ArcMarkedSurface ((𝓡∂ 1).prod (𝓡∂ 1)) (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1),
      ∃ L₁ L₂ L : S.StatedTangle, L₁.ribbon.Nonempty ∧ L₁.IsStack L₂ L ∧
        ∀ y ∈ L.ribbon, 0 < (y.2 : ℝ) := by
  intro S
  have hc : ∀ θ : Circle, |(θ : ℂ).re| ≤ 1 ∧ |(θ : ℂ).im| ≤ 1 := fun θ =>
    ⟨(Complex.abs_re_le_norm _).trans (Circle.norm_coe θ).le,
      (Complex.abs_im_le_norm _).trans (Circle.norm_coe θ).le⟩
  have hr : ∀ (s : I) (t : ℝ), |t| ≤ 1 → -(1 / 2) ≤ (1 + (s : ℝ)) / 4 * t ∧
      (1 + (s : ℝ)) / 4 * t ≤ 1 / 2 := fun s t ht => by
    have h0 : 0 ≤ (1 + (s : ℝ)) / 4 := by linarith [s.2.1]
    have h1 : (1 + (s : ℝ)) / 4 ≤ 1 / 2 := by linarith [s.2.2]
    have := abs_le.mp ht
    constructor <;> nlinarith
  let f : C(Circle × I × I, (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1) :=
    ⟨fun x => ((⟨(1 + (x.2.1 : ℝ)) / 4 * (x.1 : ℂ).re, by
        constructor <;> linarith [hr x.2.1 _ (hc x.1).1]⟩,
      ⟨(1 + (x.2.1 : ℝ)) / 4 * (x.1 : ℂ).im, by
        constructor <;> linarith [hr x.2.1 _ (hc x.1).2]⟩),
      ⟨(2 * (x.2.2 : ℝ) - 1) / 8, by constructor <;> linarith [x.2.2.2.1, x.2.2.2.2]⟩),
      by fun_prop⟩
  let g : C(Circle × I × I, (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1) :=
    ⟨fun x => thickeningHalf (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) true (f x), by
      simp only [thickeningHalf, if_true]; fun_prop⟩
  have hf : Function.Injective f := by
    rintro ⟨θ, s, u⟩ ⟨θ', s', u'⟩ h
    simp only [f, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨⟨hre, him⟩, hu⟩ := h
    have hre' := congrArg Subtype.val hre
    have him' := congrArg Subtype.val him
    have hu' := congrArg Subtype.val hu
    have hz : (((1 + (s : ℝ)) / 4 : ℝ) : ℂ) * θ = (((1 + (s' : ℝ)) / 4 : ℝ) : ℂ) * θ' :=
      Complex.ext (by simpa using hre') (by simpa using him')
    have hn := congrArg norm hz
    have hs0 : 0 < (1 + (s : ℝ)) / 4 := by linarith [s.2.1]
    have hs0' : 0 < (1 + (s' : ℝ)) / 4 := by linarith [s'.2.1]
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs0, abs_of_pos hs0'] at hn
    have hs : s = s' := Subtype.ext (by linarith)
    subst hs
    have hθ : θ = θ' := Circle.ext (mul_left_cancel₀ (by exact_mod_cast hs0.ne') hz)
    have hu'' : u = u' := Subtype.ext (by linarith)
    rw [hθ, hu'']
  have hg : Function.Injective g := by
    intro x y h
    apply hf
    simp only [g, thickeningHalf, if_true, ContinuousMap.coe_mk, Prod.mk.injEq,
      Subtype.mk.injEq] at h
    exact Prod.ext h.1 (Subtype.ext (by linarith [h.2]))
  have hint : ∀ y : (Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1,
      |(y.1.1 : ℝ)| < 1 → |(y.1.2 : ℝ)| < 1 → |(y.2 : ℝ)| < 1 →
      y ∈ (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)).interior
        ((Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1) := by
    intro y h1 h2 h3
    rw [ModelWithCorners.interior_prod, ModelWithCorners.interior_prod]
    exact ⟨⟨Icc_isInteriorPoint_interior (abs_lt.mp h1),
      Icc_isInteriorPoint_interior (abs_lt.mp h2)⟩, Icc_isInteriorPoint_interior (abs_lt.mp h3)⟩
  let T : (ℓ : FramedLink ((Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1)) →
      (∀ k x, ℓ.toFun k x ∈ (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)).interior
        ((Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1)) → S.StatedTangle := fun ℓ hℓ =>
    { link := ℓ, κ := Empty, arc := Empty.elim, injective := fun p => p.1.elim,
      disjoint := fun _ _ a => a.elim, link_mem := hℓ, arc_mem := fun a => a.elim,
      end_mem := fun a => a.elim, end_vertical := fun a => a.elim, end_up := fun a => a.elim,
      heights_ne := fun a => a.elim, state := Empty.elim }
  have hribbon : ∀ ℓ hℓ, (T ℓ hℓ).ribbon = ℓ.ribbon := by
    intro ℓ hℓ
    ext y
    simp [T, Tangle.ribbon]
  let ℓ₁ : FramedLink ((Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1) :=
    ⟨Unit, fun _ => f, fun p q h => Prod.ext (Subsingleton.elim _ _) (hf h)⟩
  let ℓ : FramedLink ((Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1) :=
    ⟨Unit, fun _ => g, fun p q h => Prod.ext (Subsingleton.elim _ _) (hg h)⟩
  have hfx : ∀ x, |((f x).1.1 : ℝ)| < 1 ∧ |((f x).1.2 : ℝ)| < 1 := fun x => by
    have h1 := hr x.2.1 _ (hc x.1).1
    have h2 := hr x.2.1 _ (hc x.1).2
    simp only [f, ContinuousMap.coe_mk]
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hfh : ∀ x, -1 / 8 ≤ ((f x).2 : ℝ) ∧ ((f x).2 : ℝ) ≤ 1 / 8 := fun x => by
    simp only [f, ContinuousMap.coe_mk]
    constructor <;> linarith [x.2.2.2.1, x.2.2.2.2]
  have hgh : ∀ x, 0 < ((g x).2 : ℝ) ∧ ((g x).2 : ℝ) < 1 := fun x => by
    have := hfh x
    simp only [g, thickeningHalf, if_true, ContinuousMap.coe_mk]
    constructor <;> linarith
  let L₁ := T ℓ₁ fun _ x => hint _ (hfx x).1 (hfx x).2
    (abs_lt.mpr ⟨by linarith [(hfh x).1], by linarith [(hfh x).2]⟩)
  let L₂ := T (FramedLink.empty _) fun k => k.elim
  let L := T ℓ fun _ x => hint _ (hfx x).1 (hfx x).2
    (abs_lt.mpr ⟨by linarith [(hgh x).1], (hgh x).2⟩)
  have hnostate : ∀ (K : S.StatedTangle), IsEmpty K.κ → ∀ y v, ¬ K.HasState y v :=
    fun K hK y v ⟨a, _⟩ => hK.false a
  refine ⟨L₁, L₂, L, ?_, ⟨?_, fun z v => ?_⟩, ?_⟩
  · rw [hribbon]
    exact ⟨_, (), 1, 0, rfl⟩
  · rw [hribbon, hribbon, hribbon]
    ext y
    simp only [FramedLink.ribbon, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, θ, s, rfl⟩
      exact Or.inl ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨k, θ, s, rfl⟩, rfl⟩ | ⟨_, ⟨k, -⟩, -⟩)
      · exact ⟨k, θ, s, rfl⟩
      · exact k.elim
  · refine iff_of_false (hnostate L (inferInstanceAs (IsEmpty Empty)) z v) ?_
    rintro (⟨w, -, hw⟩ | ⟨w, -, hw⟩)
    exacts [hnostate L₁ (inferInstanceAs (IsEmpty Empty)) w v hw,
      hnostate L₂ (inferInstanceAs (IsEmpty Empty)) w v hw]
  · rw [hribbon]
    rintro y ⟨k, θ, s, rfl⟩
    exact (hgh _).1

/-- In `K(S¹ × [0,1])` over `ℤ` (the thickened annulus), no nonempty framed link has generator `1`:
the augmentation `[L] ↦ 1` if `L = ∅`, `0` otherwise, respects stacking and `[∅] = 1` (emptiness of
the ribbon is isotopy invariant). Rules out the constant-`1` map as `FramedLinkAlgebra.of`.
Catalogue: qt-def-framed-link-algebra. -/
theorem framedLinkAlgebra_of_ne_one_of_nonempty :
    ∀ L : FramedLink ((Circle × I) × Ioo (-1 : ℝ) 1), L.ribbon.Nonempty →
      FramedLinkAlgebra.of (Circle × I) ℤ L ≠ 1 := by
  classical
  intro L hL h
  let e : FreeAlgebra ℤ (FramedLinkClass ((Circle × I) × Ioo (-1 : ℝ) 1)) →ₐ[ℤ] ℤ :=
    FreeAlgebra.lift ℤ (Quot.lift (fun L => if L.ribbon = ∅ then (1 : ℤ) else 0) (by
      rintro L L' ⟨φ, -, hφ⟩
      simp only [← hφ, Set.image_eq_empty]))
  let ε : FramedLinkAlgebra (Circle × I) ℤ →ₐ[ℤ] ℤ := RingQuot.liftAlgHom ℤ ⟨e, by
    rintro x y (⟨L₁, L₂, L, -, -, hL, rfl, rfl⟩ | ⟨L, hL, rfl, rfl⟩)
    · simp only [map_mul, e, FreeAlgebra.lift_ι_apply, hL, Set.union_empty_iff]
      split_ifs <;> simp_all
    · simp [e, hL]⟩
  have h' := congrArg ε h
  rw [map_one, FramedLinkAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply] at h'
  simp [e, hL.ne_empty] at h'

end RefinedTraceSanity
