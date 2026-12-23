import Canon.Bordism.Higher.Postcompose
import Canon.Published2.StructuredBordism.BundleMap

/-!
# Tests for bundle maps

The identity is a bundle map, bundle maps compose, and the canonical map from a pullback `f^*E` to
`E` is one; between trivial bundles they are the continuous families of linear isomorphisms.  The
map of base spaces under a bundle map of vector bundles is continuous, so that the notion is that
of the fibrewise isomorphisms along which the library changes the tangential structure of bordisms.

The zero map of a trivial line bundle is continuous and linear on the fibres but is no bundle map,
and neither is the map of the trivial line bundle over the real line that reverses the fibres over
the negative numbers: it is a linear isomorphism on every fibre, but it is not continuous.
-/

namespace Published2.StructuredBordism.BundleMapTest

open Bundle Published2.StructuredBordism

section General

variable {X X' X'' F F' F'' : Type*} {E : X → Type*} {E' : X' → Type*} {E'' : X'' → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommMonoid (E' x)] [∀ x, Module ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')]
  [∀ x, AddCommMonoid (E'' x)] [∀ x, Module ℝ (E'' x)] [TopologicalSpace (TotalSpace F'' E'')]

/-- The identity of a bundle is a bundle map. -/
theorem isBundleMap_id : IsBundleMap (id : TotalSpace F E → TotalSpace F E) :=
  ⟨continuous_id, fun x => ⟨x, .refl ℝ _, fun _ => rfl⟩⟩

/-- Bundle maps compose. -/
theorem isBundleMap_comp {Φ : TotalSpace F E → TotalSpace F' E'}
    {Ψ : TotalSpace F' E' → TotalSpace F'' E''} (hΨ : IsBundleMap Ψ) (hΦ : IsBundleMap Φ) :
    IsBundleMap (Ψ ∘ Φ) := by
  refine ⟨hΨ.1.comp hΦ.1, fun x => ?_⟩
  obtain ⟨y, e, he⟩ := hΦ.2 x
  obtain ⟨z, e', he'⟩ := hΨ.2 y
  exact ⟨z, e.trans e', fun v => (congrArg Ψ (he v)).trans (he' (e v))⟩

/-- A bundle map carries fibres to fibres of the same dimension. -/
theorem exists_finrank_eq {Φ : TotalSpace F E → TotalSpace F' E'} (hΦ : IsBundleMap Φ) (x : X) :
    Module.finrank ℝ (E x) = Module.finrank ℝ (E' (Φ ⟨x, 0⟩).proj) := by
  obtain ⟨y, e, he⟩ := hΦ.2 x
  rw [he]
  exact e.finrank_eq

end General

/-- The canonical map from the pullback of a bundle along a continuous map `f` to the bundle is a
bundle map. -/
theorem isBundleMap_pullbackLift {Y X F : Type*} {E : X → Type*} [TopologicalSpace Y]
    [TopologicalSpace X] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] (f : C(Y, X)) :
    IsBundleMap (Pullback.lift f : TotalSpace F (f *ᵖ E) → TotalSpace F E) :=
  ⟨Pullback.continuous_lift F E f, fun y => ⟨f y, .refl ℝ _, fun _ => rfl⟩⟩

/-- For vector bundles the map of base spaces under a bundle map is continuous, so bundle maps are
the fibrewise isomorphisms along which structures on bordisms are changed. -/
theorem isBundleMap_iff_isFibrewiseIso {X X' F F' : Type} {E : X → Type} {E' : X' → Type}
    [TopologicalSpace X] [TopologicalSpace X'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
    [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
    [VectorBundle ℝ F' E'] (Φ : TotalSpace F E → TotalSpace F' E') :
    IsBundleMap Φ ↔ HigherBord.IsFibrewiseIso fun p : Unit × TotalSpace F E => Φ p.2 := by
  constructor
  · rintro ⟨hΦ, h⟩
    choose y e he using h
    have hy : y = fun x => (Φ (zeroSection F E x)).proj := funext fun x =>
      (congrArg TotalSpace.proj (he x 0)).symm
    refine ⟨hΦ.comp continuous_snd, fun _ => y, fun _ => e, ?_, fun p => he p.2.proj p.2.snd⟩
    rw [hy]
    exact ((FiberBundle.continuous_proj F' E').comp
      (hΦ.comp (Trivialization.continuous_zeroSection ℝ))).comp continuous_snd
  · rintro ⟨hΦ, ψ, Ψ, -, h⟩
    exact ⟨hΦ.comp (Continuous.prodMk_right ()), fun x => ⟨ψ () x, Ψ () x, fun v => h ((), ⟨x, v⟩)⟩⟩

/-! ### Trivial bundles -/

/-- Between trivial bundles a bundle map is a continuous map of base spaces with a continuous
family of linear isomorphisms. -/
theorem isBundleMap_trivial_iff {X X' F F' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F] [AddCommMonoid F'] [Module ℝ F']
    [TopologicalSpace F'] (f : X → X') (A : X → F →ₗ[ℝ] F') :
    IsBundleMap (fun p : TotalSpace F (Trivial X F) =>
        (⟨f p.proj, A p.proj p.snd⟩ : TotalSpace F' (Trivial X' F'))) ↔
      Continuous f ∧ (Continuous fun p : X × F => A p.1 p.2) ∧ ∀ x, Function.Bijective (A x) := by
  have key : (Continuous fun p : TotalSpace F (Trivial X F) =>
      (⟨f p.proj, A p.proj p.snd⟩ : TotalSpace F' (Trivial X' F'))) ↔
      (Continuous fun p : X × F => f p.1) ∧ Continuous fun p : X × F => A p.1 p.2 := by
    rw [← (Trivial.homeomorphProd X' F').comp_continuous_iff,
      ← (Trivial.homeomorphProd X F).symm.comp_continuous_iff']
    exact continuous_prodMk
  constructor
  · rintro ⟨hc, h⟩
    obtain ⟨h₁, h₂⟩ := key.1 hc
    refine ⟨h₁.comp (Continuous.prodMk_left (0 : F)), h₂, fun x => ?_⟩
    obtain ⟨y, e, he⟩ := h x
    obtain rfl : f x = y := congrArg TotalSpace.proj (he 0)
    have : ⇑(A x) = e := funext fun v => eq_of_heq (TotalSpace.mk.inj (he v)).2
    exact this ▸ e.bijective
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨key.2 ⟨h₁.comp continuous_fst, h₂⟩,
      fun x => ⟨f x, LinearEquiv.ofBijective (A x) (h₃ x), fun _ => rfl⟩⟩

/-- The zero map of a trivial line bundle is no bundle map. -/
theorem not_isBundleMap_zero :
    ¬ IsBundleMap fun p : TotalSpace ℝ (Trivial ℝ ℝ) =>
      (⟨p.proj, 0⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) := by
  intro h
  obtain ⟨-, -, h⟩ := (isBundleMap_trivial_iff (fun x : ℝ => x) fun _ => (0 : ℝ →ₗ[ℝ] ℝ)).1 h
  exact one_ne_zero ((h 0).1 (rfl : (0 : ℝ →ₗ[ℝ] ℝ) 1 = (0 : ℝ →ₗ[ℝ] ℝ) 0))

/-- The map of the trivial line bundle over the real line that reverses the fibres over the
negative numbers is a linear isomorphism on every fibre, but it is no bundle map, as it is not
continuous. -/
theorem not_isBundleMap_reverse :
    ¬ IsBundleMap fun p : TotalSpace ℝ (Trivial ℝ ℝ) =>
      (⟨p.proj, (if p.proj < 0 then (-1 : ℝ) else 1) * p.snd⟩ : TotalSpace ℝ (Trivial ℝ ℝ)) := by
  intro h
  obtain ⟨-, h, -⟩ := (isBundleMap_trivial_iff (fun x : ℝ => x) fun x =>
    LinearMap.lsmul ℝ ℝ (if x < 0 then (-1 : ℝ) else 1)).1 h
  have hg : Continuous fun x : ℝ => (if x < 0 then (-1 : ℝ) else 1) * 1 :=
    h.comp (Continuous.prodMk_left (1 : ℝ))
  have ho : IsOpen (Set.Ici (0 : ℝ)) := by
    convert isOpen_Ioi (a := (0 : ℝ)).preimage hg using 1
    ext x
    rcases lt_or_ge x 0 with hx | hx
    · simp only [Set.mem_Ici, Set.mem_preimage, Set.mem_Ioi, hx, if_true]
      exact iff_of_false hx.not_ge (by norm_num)
    · simp [hx, hx.not_gt]
  have h₀ : (0 : ℝ) ∈ interior (Set.Ici (0 : ℝ)) := ho.interior_eq.symm ▸ Set.self_mem_Ici
  rw [interior_Ici] at h₀
  exact lt_irrefl (0 : ℝ) h₀

end Published2.StructuredBordism.BundleMapTest
