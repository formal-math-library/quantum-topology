/-
Tests for the relative skein module of a family of relative framed links.
-/
import Canon.Skein.Relative.FamilyModule
import Canon.Skein.RelativeKauffman.Sanity
import Canon.Lemmas.Supplements.TurnedArcs.LeftInverse
import Canon.Lemmas.Skein.HalfPlaneDisc
import Canon.Lemmas.Skein.RelativeKauffman.TurnBands

/-!
# Tests for the relative skein module of a family of links

* The skein relations hold for the classes of the links of the family
  (`Supplements.FamilySkein.mk_skeinTriple`, `Supplements.FamilySkein.mk_trivialUnion`), which
  span the module (`Supplements.FamilySkein.hom_ext`), and the module is universal for them
  (`Supplements.FamilySkein.existsUnique_lift`).  Isotopic links have the same class
  (`Supplements.FamilySkein.mk_eq_of_relIsotopic`), and the family counts up to isotopy
  (`Supplements.FamilySkein.exists_linearEquiv_of_isotopic`).
* The family of all relative framed links gives the relative Kauffman bracket skein module of
  Definition 3.8 (`Supplements.FamilySkein.exists_linearEquiv_relSkeinModule`), for a manifold
  without framed points the Kauffman bracket skein module
  (`Supplements.FamilySkein.exists_linearEquiv_skeinModule`).  The empty family gives zero
  (`Supplements.FamilySkein.subsingleton_empty`).
* Relations through other links do not count.  The framed links with an even number of components
  satisfy no relation (`Supplements.FamilySkein.exists_lift_even`), though the trivial link of two
  components is a multiple of the empty link in the module of all links
  (`Supplements.FamilySkein.mk_unlink_ne_smul`).
* **The links that respect the directions of the framed points.**  Their module is a part of the
  relative skein module (`Supplements.FamilySkein.exists_injective_directed`): the other links
  impose no further relations between them.  On two framed points the relative skein module is the
  product of this module and that of the other links
  (`Supplements.FamilySkein.exists_linearEquiv_prod`).
* Larger families and regions, and orientation-preserving diffeomorphisms, induce linear maps
  (`Supplements.FamilySkein.exists_map`, `Supplements.FamilySkein.exists_linearEquiv_image`).
* A full twist of the framing multiplies a class by `-A³`
  (`Supplements.FamilySkein.mk_of_isRelFramingTwist`), and the crossing of two arcs between four
  framed points is resolved by the skein relation (`Supplements.FamilySkein.mk_crossing_column`).
* The flat half annulus in the thickened half-plane has a class which is not zero, and it is zero
  for the other choice of directions (`Supplements.FamilySkein.mk_halfAnnulus_ne_zero`).  The
  links that respect the directions do not span the relative skein module
  (`Supplements.FamilySkein.not_surjective_directed`).
-/

namespace Supplements.FamilySkein

open Set Skein Skein.FamilySkeinModule
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

section Module

variable (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
  (R : Type*) [CommRing R] (A : Rˣ) (𝓛 : Set (Set W))

/-- The class of a link of the family is the class of the generator of its isotopy class. -/
theorem mk_link (L : Link I N ξ 𝓛) :
    mk o N ξ R A 𝓛 L.1.1 = Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1) :=
  dif_pos ⟨L.1.2, L.2⟩

/-- A subset which is not isotopic to a link of the family has class zero. -/
theorem mk_eq_zero {L : Set W} (h : ∀ K ∈ 𝓛, ∀ (hK : IsRelLink I N ξ K) (hL : IsRelLink I N ξ L),
    ¬ RelIsotopic I N ξ ⟨K, hK⟩ ⟨L, hL⟩) : mk o N ξ R A 𝓛 L = 0 :=
  dif_neg fun ⟨hL, K, hK, hKL⟩ => h K.1 hK K.2 hL hKL

/-- A subset which is no relative framed link has class zero. -/
theorem mk_of_not_isRelLink {L : Set W} (h : ¬ IsRelLink I N ξ L) : mk o N ξ R A 𝓛 L = 0 :=
  mk_eq_zero o N ξ R A 𝓛 fun _ _ _ hL => (h hL).elim

/-- Isotopic links have the same class, whether or not they belong to the family. -/
theorem mk_eq_of_relIsotopic {L L' : RelLink I N ξ} (h : RelIsotopic I N ξ L L') :
    mk o N ξ R A 𝓛 L.1 = mk o N ξ R A 𝓛 L'.1 := by
  by_cases hL : ∃ K : RelLink I N ξ, K.1 ∈ 𝓛 ∧ RelIsotopic I N ξ K L
  · have hL' : ∃ K : RelLink I N ξ, K.1 ∈ 𝓛 ∧ RelIsotopic I N ξ K L' :=
      hL.imp fun K hK => ⟨hK.1, .trans _ _ _ hK.2 h⟩
    rw [mk_link o N ξ R A 𝓛 ⟨L, hL⟩, mk_link o N ξ R A 𝓛 ⟨L', hL'⟩]
    exact congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c 1)) (Quot.sound h)
  · rw [mk_eq_zero o N ξ R A 𝓛 fun K hK hK' _ h' => hL ⟨⟨K, hK'⟩, hK, h'⟩,
      mk_eq_zero o N ξ R A 𝓛 fun K hK hK' _ h' => hL ⟨⟨K, hK'⟩, hK, .trans _ _ _ h' (.symm _ _ h)⟩]

/-- The skein relation `L₊ = A L₀ + A⁻¹ L∞` for links isotopic to links of the family. -/
theorem mk_skeinTriple_link (Lp L0 Li : Link I N ξ 𝓛)
    (h : IsRelSkeinTriple o N ξ Lp.1.1 L0.1.1 Li.1.1) :
    mk o N ξ R A 𝓛 Lp.1.1 = (A : R) • mk o N ξ R A 𝓛 L0.1.1 +
      ((A⁻¹ : Rˣ) : R) • mk o N ξ R A 𝓛 Li.1.1 := by
  rw [mk_link, mk_link, mk_link]
  have key : (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ Lp) (1 : R) -
      (A : R) • Finsupp.single (Quot.mk _ L0) 1 - ((A⁻¹ : Rˣ) : R) •
      Finsupp.single (Quot.mk _ Li) 1) : FamilySkeinModule o N ξ R A 𝓛) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (.inl ⟨Lp, L0, Li, h, rfl⟩))
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero] at key
  exact key

/-- The relation `L ⊔ O = -(A² + A⁻²) L` for links isotopic to links of the family. -/
theorem mk_trivialUnion_link (L L' : Link I N ξ 𝓛) (h : IsRelTrivialUnion o N ξ L.1.1 L'.1.1) :
    mk o N ξ R A 𝓛 L'.1.1 = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
      mk o N ξ R A 𝓛 L.1.1) := by
  rw [mk_link, mk_link]
  have key : (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L') (1 : R) +
      ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
      Finsupp.single (Quot.mk _ L) 1) : FamilySkeinModule o N ξ R A 𝓛) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (.inr ⟨L, L', h, rfl⟩))
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, ← eq_neg_iff_add_eq_zero] at key
  exact key

/-- The skein relation `L₊ = A L₀ + A⁻¹ L∞` for a skein triple of links of the family. -/
theorem mk_skeinTriple {Lp L0 Li : Set W} (hp : Lp ∈ 𝓛) (h0 : L0 ∈ 𝓛) (hi : Li ∈ 𝓛)
    (h : IsRelSkeinTriple o N ξ Lp L0 Li) :
    mk o N ξ R A 𝓛 Lp = (A : R) • mk o N ξ R A 𝓛 L0 + ((A⁻¹ : Rˣ) : R) • mk o N ξ R A 𝓛 Li :=
  mk_skeinTriple_link o N ξ R A 𝓛 ⟨⟨Lp, h.isRelLink⟩, ⟨Lp, h.isRelLink⟩, hp, .refl _⟩
    ⟨⟨L0, h.1⟩, ⟨L0, h.1⟩, h0, .refl _⟩ ⟨⟨Li, h.2.1⟩, ⟨Li, h.2.1⟩, hi, .refl _⟩ h

/-- The relation `L ⊔ O = -(A² + A⁻²) L` for a link of the family whose union with a trivial framed
knot belongs to the family. -/
theorem mk_trivialUnion {L L' : Set W} (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛)
    (h : IsRelTrivialUnion o N ξ L L') :
    mk o N ξ R A 𝓛 L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
      mk o N ξ R A 𝓛 L) :=
  mk_trivialUnion_link o N ξ R A 𝓛 ⟨⟨L, h.1⟩, ⟨L, h.1⟩, hL, .refl _⟩
    ⟨⟨L', h.2.1⟩, ⟨L', h.2.1⟩, hL', .refl _⟩ h

variable {o N ξ R A 𝓛} in
/-- Linear maps which agree on the links of the family are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module R M]
    {F G : FamilySkeinModule o N ξ R A 𝓛 →ₗ[R] M}
    (h : ∀ L ∈ 𝓛, F (mk o N ξ R A 𝓛 L) = G (mk o N ξ R A 𝓛 L)) : F = G := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction v using Finsupp.induction_linear with
  | zero => exact (map_zero F).trans (map_zero G).symm
  | add f g hf hg => exact (map_add F _ _).trans ((congrArg₂ _ hf hg).trans (map_add G _ _).symm)
  | single c r =>
    obtain ⟨⟨L, K, hK, hKL⟩, rfl⟩ := Quot.exists_rep c
    have h0 : (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨L, K, hK, hKL⟩) r) :
        (LinkClass I N ξ 𝓛 →₀ R) ⧸ Submodule.span R (relators o N ξ R A 𝓛)) =
        r • Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨L, K, hK, hKL⟩) 1) := by
      rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    have h1 : (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ ⟨L, K, hK, hKL⟩) r) :
        FamilySkeinModule o N ξ R A 𝓛) = r • mk o N ξ R A 𝓛 K.1 :=
      h0.trans (congrArg (r • ·) ((mk_link o N ξ R A 𝓛 ⟨L, K, hK, hKL⟩).symm.trans
        (mk_eq_of_relIsotopic o N ξ R A 𝓛 hKL).symm))
    exact (congrArg F h1).trans ((map_smul F _ _).trans ((congrArg (r • ·) (h _ hK)).trans
      ((map_smul G _ _).symm.trans (congrArg G h1.symm))))

/-- A function on the links of the family, up to isotopy, which does not change under isotopy and
satisfies the two skein relations is induced by a linear map. -/
theorem exists_lift {M : Type*} [AddCommGroup M] [Module R M] (f : Set W → M)
    (hiso : ∀ L L' : Link I N ξ 𝓛, RelIsotopic I N ξ L.1 L'.1 → f L.1.1 = f L'.1.1)
    (hskein : ∀ Lp L0 Li : Link I N ξ 𝓛, IsRelSkeinTriple o N ξ Lp.1.1 L0.1.1 Li.1.1 →
      f Lp.1.1 = (A : R) • f L0.1.1 + ((A⁻¹ : Rˣ) : R) • f Li.1.1)
    (htriv : ∀ L L' : Link I N ξ 𝓛, IsRelTrivialUnion o N ξ L.1.1 L'.1.1 →
      f L'.1.1 = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L.1.1)) :
    ∃ F : FamilySkeinModule o N ξ R A 𝓛 →ₗ[R] M,
      ∀ L : Link I N ξ 𝓛, F (mk o N ξ R A 𝓛 L.1.1) = f L.1.1 := by
  let w : LinkClass I N ξ 𝓛 → M := Quot.lift (fun L => f L.1.1) hiso
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination R w) (Submodule.span_le.2 ?_), fun L => ?_⟩
  · rintro _ (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · have h1 := hskein _ _ _ h
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul,
        Finsupp.linearCombination_single, one_smul]
      rw [sub_sub, sub_eq_zero]
      exact h1
    · have h1 := htriv _ _ h
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul,
        Finsupp.linearCombination_single, one_smul]
      rw [← eq_neg_iff_add_eq_zero]
      exact h1
  · rw [mk_link]
    exact (Finsupp.linearCombination_single R 1 _).trans (one_smul R (f L.1.1))

/-- **The universal property.**  Let the family contain with each link all links isotopic to it.  A
function on its links which does not change under isotopy and satisfies the skein relations between
links of the family is induced by one linear map. -/
theorem existsUnique_lift (h𝓛 : ∀ L ∈ 𝓛, ∀ L', RelBandIsotopic I N ξ L L' → L' ∈ 𝓛) {M : Type*}
    [AddCommGroup M] [Module R M] (f : Set W → M)
    (hiso : ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, RelBandIsotopic I N ξ L L' → f L = f L')
    (hskein : ∀ Lp ∈ 𝓛, ∀ L0 ∈ 𝓛, ∀ Li ∈ 𝓛, IsRelSkeinTriple o N ξ Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li)
    (htriv : ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, IsRelTrivialUnion o N ξ L L' →
      f L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L)) :
    ∃! F : FamilySkeinModule o N ξ R A 𝓛 →ₗ[R] M,
      ∀ L ∈ 𝓛, IsRelLink I N ξ L → F (mk o N ξ R A 𝓛 L) = f L := by
  classical
  have hmem : ∀ L : Link I N ξ 𝓛, L.1.1 ∈ 𝓛 := fun L => by
    obtain ⟨K, hK, h⟩ := L.2
    exact (iff_of_eq (RelIsotopic.eq_of_forall_relBandIsotopic (fun L : RelLink I N ξ => L.1 ∈ 𝓛)
      (fun _ _ h => propext ⟨fun h' => h𝓛 _ h' _ h, fun h' => h𝓛 _ h' _ h.symm⟩) h)).1 hK
  have hf : ∀ L L' : Link I N ξ 𝓛, RelIsotopic I N ξ L.1 L'.1 → f L.1.1 = f L'.1.1 :=
    fun L L' h => by
      have := RelIsotopic.eq_of_forall_relBandIsotopic
        (fun L : RelLink I N ξ => if L.1 ∈ 𝓛 then f L.1 else 0) (fun K K' h => by
          by_cases hK : K.1 ∈ 𝓛
          · simp only [if_pos hK, if_pos (h𝓛 _ hK _ h), hiso _ hK _ (h𝓛 _ hK _ h) h]
          · simp only [if_neg hK, if_neg fun h' => hK (h𝓛 _ h' _ h.symm)]) h
      simpa only [if_pos (hmem L), if_pos (hmem L')] using this
  obtain ⟨F, hF⟩ := exists_lift o N ξ R A 𝓛 f hf
    (fun Lp L0 Li => hskein _ (hmem Lp) _ (hmem L0) _ (hmem Li))
    fun L L' => htriv _ (hmem L) _ (hmem L')
  have hF' : ∀ L ∈ 𝓛, IsRelLink I N ξ L → F (mk o N ξ R A 𝓛 L) = f L :=
    fun L hL h => hF ⟨⟨L, h⟩, ⟨L, h⟩, hL, .refl _⟩
  refine ⟨F, hF', fun G hG => hom_ext fun L hL => ?_⟩
  by_cases h : IsRelLink I N ξ L
  · rw [hF' L hL h, hG L hL h]
  · rw [mk_of_not_isRelLink o N ξ R A 𝓛 h, map_zero, map_zero]

/-- **The family counts up to isotopy.**  Two families, each link of which is isotopic to a link of
the other, have the same module, in which each link has the same class. -/
theorem exists_linearEquiv_of_isotopic {𝓛 𝓛' : Set (Set W)}
    (h : ∀ K ∈ 𝓛, IsRelLink I N ξ K → ∃ K' ∈ 𝓛', RelBandIsotopic I N ξ K' K)
    (h' : ∀ K' ∈ 𝓛', IsRelLink I N ξ K' → ∃ K ∈ 𝓛, RelBandIsotopic I N ξ K K') :
    ∃ e : FamilySkeinModule o N ξ R A 𝓛 ≃ₗ[R] FamilySkeinModule o N ξ R A 𝓛',
      ∀ L ∈ 𝓛, e (mk o N ξ R A 𝓛 L) = mk o N ξ R A 𝓛' L := by
  have key : ∀ {𝓛 𝓛' : Set (Set W)},
      (∀ K ∈ 𝓛, IsRelLink I N ξ K → ∃ K' ∈ 𝓛', RelBandIsotopic I N ξ K' K) →
      ∃ f : FamilySkeinModule o N ξ R A 𝓛 →ₗ[R] FamilySkeinModule o N ξ R A 𝓛',
        ∀ L : Link I N ξ 𝓛, f (mk o N ξ R A 𝓛 L.1.1) = mk o N ξ R A 𝓛' L.1.1 := by
    intro 𝓛 𝓛' h
    have hl : ∀ L : Link I N ξ 𝓛, ∃ K : RelLink I N ξ, K.1 ∈ 𝓛' ∧ RelIsotopic I N ξ K L.1 :=
      fun ⟨L, K, hK, hKL⟩ => by
        obtain ⟨K', hK', h1⟩ := h K.1 hK K.2
        exact ⟨⟨K', h1.isRelLink_left⟩, hK', .trans _ _ _ (.rel _ _ h1) hKL⟩
    exact exists_lift o N ξ R A 𝓛 (mk o N ξ R A 𝓛')
      (fun _ _ h => mk_eq_of_relIsotopic o N ξ R A 𝓛' h)
      (fun Lp L0 Li h => mk_skeinTriple_link o N ξ R A 𝓛' ⟨_, hl Lp⟩ ⟨_, hl L0⟩ ⟨_, hl Li⟩ h)
      fun L L' h => mk_trivialUnion_link o N ξ R A 𝓛' ⟨_, hl L⟩ ⟨_, hl L'⟩ h
  obtain ⟨f, hf⟩ := key h
  obtain ⟨g, hg⟩ := key h'
  have hf' : ∀ L ∈ 𝓛, f (mk o N ξ R A 𝓛 L) = mk o N ξ R A 𝓛' L := fun L hL => by
    by_cases hL' : IsRelLink I N ξ L
    · exact hf ⟨⟨L, hL'⟩, ⟨L, hL'⟩, hL, .refl _⟩
    · rw [mk_of_not_isRelLink o N ξ R A 𝓛 hL', map_zero, mk_of_not_isRelLink o N ξ R A 𝓛' hL']
  refine ⟨.ofLinearMap f g (hom_ext fun L hL => ?_) (hom_ext fun L hL => ?_), hf'⟩
  · by_cases hL' : IsRelLink I N ξ L
    · obtain ⟨K, hK, h1⟩ := h' L hL hL'
      exact (congrArg f (hg ⟨⟨L, hL'⟩, ⟨L, hL'⟩, hL, .refl _⟩)).trans
        (hf ⟨⟨L, hL'⟩, ⟨K, h1.isRelLink_left⟩, hK, .rel _ _ h1⟩)
    · rw [mk_of_not_isRelLink o N ξ R A 𝓛' hL', map_zero, map_zero]
  · by_cases hL' : IsRelLink I N ξ L
    · obtain ⟨K, hK, h1⟩ := h L hL hL'
      exact (congrArg g (hf' L hL)).trans
        (hg ⟨⟨L, hL'⟩, ⟨K, h1.isRelLink_left⟩, hK, .rel _ _ h1⟩)
    · rw [mk_of_not_isRelLink o N ξ R A 𝓛 hL', map_zero, map_zero]

/-- The classes in the relative skein module of all links: the module of a family maps to it. -/
theorem exists_map_relSkeinModule :
    ∃ f : FamilySkeinModule o N ξ R A 𝓛 →ₗ[R] RelSkeinModule o N ξ R A,
      ∀ L ∈ 𝓛, f (mk o N ξ R A 𝓛 L) = RelSkeinModule.mk o N ξ R A L := by
  obtain ⟨F, hF⟩ := exists_lift o N ξ R A 𝓛 (RelSkeinModule.mk o N ξ R A)
    (fun _ _ h => RelSkeinModule.mk_eq_of_relIsotopic o N ξ R A h)
    (fun _ _ _ h => RelSkeinModule.mk_skeinTriple o N ξ R A h)
    fun _ _ h => RelSkeinModule.mk_trivialUnion o N ξ R A h
  refine ⟨F, fun L hL => ?_⟩
  by_cases h : IsRelLink I N ξ L
  · exact hF ⟨⟨L, h⟩, ⟨L, h⟩, hL, .refl _⟩
  · rw [mk_of_not_isRelLink o N ξ R A 𝓛 h, map_zero, RelSkeinModule.mk_of_not_isRelLink o N ξ R A h]

/-- **The family of all relative framed links**, and any other that holds all of them, gives the
relative Kauffman bracket skein module of Definition 3.8, `Skein.RelSkeinModule`. -/
theorem exists_linearEquiv_relSkeinModule (h𝓛 : ∀ L, IsRelLink I N ξ L → L ∈ 𝓛) :
    ∃ e : FamilySkeinModule o N ξ R A 𝓛 ≃ₗ[R] RelSkeinModule o N ξ R A,
      ∀ L, e (mk o N ξ R A 𝓛 L) = RelSkeinModule.mk o N ξ R A L := by
  obtain ⟨F, hF⟩ := exists_map_relSkeinModule o N ξ R A 𝓛
  have hlink : ∀ (L) (h : IsRelLink I N ξ L), ∃ K : RelLink I N ξ, K.1 ∈ 𝓛 ∧
      RelIsotopic I N ξ K ⟨L, h⟩ := fun L h => ⟨⟨L, h⟩, h𝓛 L h, .refl _⟩
  have hF' : ∀ L, F (mk o N ξ R A 𝓛 L) = RelSkeinModule.mk o N ξ R A L := fun L => by
    by_cases h : IsRelLink I N ξ L
    · exact hF L (h𝓛 L h)
    · rw [mk_of_not_isRelLink o N ξ R A 𝓛 h, map_zero,
        RelSkeinModule.mk_of_not_isRelLink o N ξ R A h]
  obtain ⟨G, hG, -⟩ := RelSkeinModule.existsUnique_lift o N ξ R A (mk o N ξ R A 𝓛)
    (fun L L' h => mk_eq_of_relIsotopic o N ξ R A 𝓛 (L := ⟨L, h.isRelLink_left⟩)
      (L' := ⟨L', h.isRelLink_right⟩) (.rel _ _ h))
    (fun Lp L0 Li h => mk_skeinTriple_link o N ξ R A 𝓛 ⟨⟨Lp, h.isRelLink⟩, hlink _ _⟩
      ⟨⟨L0, h.1⟩, hlink _ _⟩ ⟨⟨Li, h.2.1⟩, hlink _ _⟩ h)
    fun L L' h => mk_trivialUnion_link o N ξ R A 𝓛 ⟨⟨L, h.1⟩, hlink _ _⟩ ⟨⟨L', h.2.1⟩, hlink _ _⟩ h
  refine ⟨.ofLinearMap F G (LinearMap.ext_on (RelSkeinModule.span_range_mk o N ξ R A) ?_)
    (hom_ext fun L hL => ?_), hF'⟩
  · rintro _ ⟨L, rfl⟩
    by_cases h : IsRelLink I N ξ L
    · exact (congrArg F (hG L h)).trans (hF' L)
    · rw [RelSkeinModule.mk_of_not_isRelLink o N ξ R A h, map_zero, map_zero]
  · by_cases h : IsRelLink I N ξ L
    · exact (congrArg G (hF' L)).trans (hG L h)
    · rw [mk_of_not_isRelLink o N ξ R A 𝓛 h, map_zero, map_zero]

/-- Over a nontrivial ring with `A + A⁻¹ = 1` no link of the family has class zero. -/
theorem mk_ne_zero [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) {L : Set W}
    (h : IsRelLink I N ξ L) (hL : L ∈ 𝓛) : mk o N ξ R A 𝓛 L ≠ 0 := fun h0 => by
  obtain ⟨F, hF⟩ := exists_map_relSkeinModule o N ξ R A 𝓛
  exact RelSkeinModule.mk_ne_zero o N ξ R A hA h ((hF L hL).symm.trans (by rw [h0, map_zero]))

/-- The module of a family which holds no relative framed link is zero. -/
theorem subsingleton_of_forall_not_isRelLink (h𝓛 : ∀ L ∈ 𝓛, ¬ IsRelLink I N ξ L) :
    Subsingleton (FamilySkeinModule o N ξ R A 𝓛) := by
  have h : (LinearMap.id : FamilySkeinModule o N ξ R A 𝓛 →ₗ[R] _) = 0 := hom_ext fun L hL => by
    rw [mk_of_not_isRelLink o N ξ R A 𝓛 (h𝓛 L hL), map_zero, map_zero]
  exact ⟨fun x y => (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm⟩

/-- The module of the empty family is zero. -/
theorem subsingleton_empty : Subsingleton (FamilySkeinModule o N ξ R A ∅) :=
  subsingleton_of_forall_not_isRelLink o N ξ R A ∅ fun _ hL => hL.elim

/-- Without framed points the module of all links of a manifold is its Kauffman bracket skein
module. -/
theorem exists_linearEquiv_skeinModule (ξ : Fin 0 → ℝ → W) :
    ∃ e : FamilySkeinModule o univ ξ R A univ ≃ₗ[R] SkeinModule o R A,
      ∀ L : FramedLink I W, e (mk o univ ξ R A univ L) = SkeinModule.mk o R A L := by
  obtain ⟨e, he⟩ := exists_linearEquiv_relSkeinModule o univ ξ R A univ fun _ _ => trivial
  obtain ⟨e', he'⟩ := RelSkeinModule.exists_linearEquiv_skeinModule o ξ R A
  exact ⟨e.trans e', fun L => (congrArg e' (he L)).trans (he' L)⟩

end Module

section Even

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **Only relations between links of the family count.**  Each skein relation joins links with even
and with odd numbers of components.  So the framed links with an even number of components satisfy
no relation: every function on them which does not change under isotopy is induced by a linear map.
-/
theorem exists_lift_even (o : Manifold.Orientation I W) (ξ : Fin 0 → ℝ → W) {M : Type*}
    [AddCommGroup M] [Module R M] (f : FramedLink I W → M)
    (hf : ∀ L L', L.IsotopicB L' → f L = f L') :
    ∃ F : FamilySkeinModule o univ ξ R A {L | Even (Nat.card (ConnectedComponents L))} →ₗ[R] M,
      ∀ L : FramedLink I W, Even (Nat.card (ConnectedComponents (L : Set W))) →
        F (mk o univ ξ R A {L | Even (Nat.card (ConnectedComponents L))} L) = f L := by
  classical
  have heven : ∀ L : Link I univ ξ {L | Even (Nat.card (ConnectedComponents L))},
      Even (RelLink.toFramedLink L.1).numComponentsB := fun L => by
    obtain ⟨K, hK, h⟩ := L.2
    have h1 := ((relIsotopic_iff_isotopic K L.1).1 h).numComponents_eq
    exact h1 ▸ hK
  let g : Set W → M := fun L => if h : IsRelLink I univ ξ L then f (RelLink.toFramedLink ⟨L, h⟩)
    else 0
  have hg : ∀ L : RelLink I univ ξ, g L.1 = f (RelLink.toFramedLink L) := fun L => dif_pos L.2
  obtain ⟨F, hF⟩ := exists_lift o univ ξ R A {L | Even (Nat.card (ConnectedComponents L))} g
    (fun L L' h => by
      rw [hg, hg]
      exact hf _ _ ((relIsotopic_iff_isotopic _ _).1 h))
    (fun Lp L0 Li h => by
      have h1 := ((isRelSkeinTriple_fin_zero_iff o (RelLink.toFramedLink Lp.1)
        (RelLink.toFramedLink L0.1) (RelLink.toFramedLink Li.1)).1 h).numComponents_cases
      have hp := heven Lp
      have h0 := heven L0
      have hi := heven Li
      rw [Nat.even_iff] at hp h0 hi
      omega)
    fun L L' h => by
      have h1 := ((isRelTrivialUnion_fin_zero_iff o (RelLink.toFramedLink L.1)
        (RelLink.toFramedLink L'.1)).1 h).numComponentsB
      have h0 := heven L
      have h0' := heven L'
      rw [Nat.even_iff] at h0 h0'
      omega
  refine ⟨F, fun L hL => ?_⟩
  have hL' := isRelLink_fin_zero_iff (ξ := ξ).2 ⟨L, rfl⟩
  exact (hF ⟨⟨L, hL'⟩, ⟨L, hL'⟩, hL, .refl _⟩).trans (hg ⟨L, hL'⟩)

/-- The trivial link with two components is a multiple of the empty link in the relative skein
module, through the trivial knot.  Without the links with an odd number of components it is none. -/
theorem mk_unlink_ne_smul [Nontrivial R] (o : Manifold.Orientation I W) (ξ : Fin 0 → ℝ → W)
    {U₁ U₂ : FramedLink I W} (h₁ : IsTrivialUnion o ∅ U₁) (h₂ : IsTrivialUnion o U₁ U₂) (r : R) :
    RelSkeinModule.mk o univ ξ R A U₂ =
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) ^ 2 •
          RelSkeinModule.mk o univ ξ R A ∅ ∧
      mk o univ ξ R A {L | Even (Nat.card (ConnectedComponents L))} U₂ ≠
        r • mk o univ ξ R A {L | Even (Nat.card (ConnectedComponents L))} ∅ := by
  have e₁ := h₁.numComponentsB
  have e₂ := h₂.numComponentsB
  rw [FramedLink.numComponents_empty] at e₁
  constructor
  · have k₁ := RelSkeinModule.mk_trivialUnion o univ ξ R A (h₁.isRelTrivialUnion_univ ξ)
    have k₂ := RelSkeinModule.mk_trivialUnion o univ ξ R A (h₂.isRelTrivialUnion_univ ξ)
    rw [FramedLink.coe_empty] at k₁
    rw [k₂, k₁, smul_neg, neg_neg, smul_smul, sq]
  · obtain ⟨F, hF⟩ := exists_lift_even R A o ξ
      (fun L : FramedLink I W => if L.numComponentsB = 2 then (1 : R) else 0) fun L L' h => by
        simp only [h.numComponents_eq]
    intro h
    have h0 := hF ∅ (by
      show Even (∅ : FramedLink I W).numComponentsB
      rw [FramedLink.numComponents_empty]
      exact Even.zero)
    have h2 := hF U₂ (by
      show Even U₂.numComponentsB
      rw [e₂, e₁]
      exact ⟨1, rfl⟩)
    rw [FramedLink.coe_empty] at h0
    rw [h, map_smul, h0, FramedLink.numComponents_empty, if_neg (by norm_num), smul_zero,
      if_pos (by rw [e₂, e₁])] at h2
    exact zero_ne_one h2

end Even

section Directed

open FurtherNotions.TransverseEnds

variable {k : ℕ} {ξ : Fin k → ℝ → W}

/-- A function on the links that respect the directions, which does not change under isotopy and
satisfies the skein relations between them, is induced by a linear map on the skein module of
directed bands, whose contact with the boundary may be of any kind. -/
theorem exists_linearMap_directed [FiniteDimensional ℝ E] (hξ : IsFramedPoints I univ ξ)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) {M : Type*} [AddCommGroup M]
    [Module R M] (f : Set W → M)
    (hiso : ∀ L L', IsDirectedRelLink I univ ξ L → IsDirectedRelLink I univ ξ L' →
      RelBandIsotopic I univ ξ L L' → f L = f L')
    (hskein : ∀ Lp L0 Li, IsDirectedRelLink I univ ξ Lp → IsDirectedRelLink I univ ξ L0 →
      IsDirectedRelLink I univ ξ Li → IsRelSkeinTriple o univ ξ Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li)
    (htriv : ∀ L L', IsDirectedRelLink I univ ξ L → IsDirectedRelLink I univ ξ L' →
      IsRelTrivialUnion o univ ξ L L' →
      f L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L)) :
    ∃ G : Directed.RelSkeinModule o univ ξ R A →ₗ[R] M, ∀ L, IsDirectedRelLink I univ ξ L →
      G (Directed.RelSkeinModule.mk o univ ξ R A L) = f L := by
  classical
  have hcomp : IsCompact (⋃ i, ξ i '' Icc (-1) 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hξ.1 i).continuousOn
  have hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ ⋃ i, ξ i '' Icc (-1) 1 := fun i t ht =>
    mem_iUnion.2 ⟨i, t, ht, rfl⟩
  have hN := isPushable_univ (I := I) hcomp
  have e : (fun i t => ξ i ((1 : Fin k → ℝ) i * t)) = ξ := by simp
  have hone : ∀ i, |(1 : Fin k → ℝ) i| = 1 := by simp
  -- the value of `f` on the isotopy class of a transverse link
  let g : RelLinkClass I univ ξ → M := Quot.lift
    (fun L => if Directed.IsRelLink I univ ξ L.1 then f L.1 else 0) fun L L' h => by
      induction h with
      | rel L L' h =>
        by_cases hL : Directed.IsRelLink I univ ξ L.1
        · have hL' := (h.toDirected hξ hL).isRelLink.2
          simp only [if_pos hL, if_pos hL', hiso _ _ ⟨L.2, hL⟩ ⟨L'.2, hL'⟩ h]
        · simp only [if_neg hL, if_neg fun h' => hL (h.reverse.toDirected hξ h').isRelLink.2]
      | refl L => rfl
      | symm L L' _ ih => exact ih.symm
      | trans L L' L'' _ _ ih ih' => exact ih.trans ih'
  have hc := hN.exists_classMap hξ hK hone
  rw [e] at hc
  obtain ⟨c, hc⟩ := hc
  let Φ : Set W → M := fun L => if h : Directed.IsRelLink I univ ξ L then g (c (Quot.mk _ ⟨L, h⟩))
    else 0
  have hΦ : ∀ L L', Directed.RelBandIsotopic I univ ξ L L' → IsRelLink I univ ξ L' →
      Φ L = f L' ∧ IsDirectedRelLink I univ ξ L' := fun L L' h hL' => by
    have h1 : c (Quot.mk _ ⟨L, h.isRelLink.1⟩) = Quot.mk _ ⟨L', hL'⟩ := by
      rw [← hc ⟨L', h.isRelLink.2⟩ hL']
      exact congrArg c (Quot.sound (.rel _ _ h))
    refine ⟨?_, hL', h.isRelLink.2⟩
    simp only [Φ, dif_pos h.isRelLink.1, h1, g, if_pos h.isRelLink.2]
  refine ⟨Directed.RelSkeinModule.lift Φ (fun L L' h => ?_) (fun Lp L0 Li h => ?_)
    fun L L' h => ?_, fun L hL => ?_⟩
  · simp only [Φ, dif_pos h.isRelLink.1, dif_pos h.isRelLink.2]
    exact congrArg (fun x => g (c x)) (Quot.sound (.rel _ _ h))
  · have h' := hN.exists_isRelSkeinTriple hξ hK hone (o := o) (Lp := Lp) (L0 := L0) (Li := Li)
    rw [e] at h'
    obtain ⟨Q, hQ, hp, h0, hi⟩ := h' h
    obtain ⟨ep, dp⟩ := hΦ _ _ hp hQ.isRelLink
    obtain ⟨e0, d0⟩ := hΦ _ _ h0 hQ.1
    obtain ⟨ei, di⟩ := hΦ _ _ hi hQ.2.1
    rw [ep, e0, ei, hskein _ _ _ dp d0 di hQ]
  · have h' := hN.exists_isRelTrivialUnion hξ hK hone (o := o) (L := L) (L' := L')
    rw [e] at h'
    obtain ⟨Q, hQ, h0, h1⟩ := h' h
    obtain ⟨e0, d0⟩ := hΦ _ _ h0 hQ.1
    obtain ⟨e1, d1⟩ := hΦ _ _ h1 hQ.2.1
    rw [e0, e1, htriv _ _ d0 d1 hQ]
  · have hL' : Directed.IsRelLink I univ ξ L := hL.2
    rw [Directed.RelSkeinModule.lift_mk _ _ _ _ hL']
    simp only [Φ, dif_pos hL', hc ⟨L, hL'⟩ hL.1, g, if_pos hL']

/-- **The links that respect the directions of the framed points.**  Their module is a part of the
relative skein module: the links of the other kind impose no further relations between them. -/
theorem exists_injective_directed (hE : Module.finrank ℝ E = 3) (hξ : IsFramedPoints I univ ξ)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ F : FamilySkeinModule o univ ξ R A {K | IsDirectedRelLink I univ ξ K} →ₗ[R]
        RelSkeinModule o univ ξ R A, Function.Injective F ∧
      ∀ L, IsDirectedRelLink I univ ξ L →
        F (mk o univ ξ R A {K | IsDirectedRelLink I univ ξ K} L) =
          RelSkeinModule.mk o univ ξ R A L := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  let 𝓛 : Set (Set W) := {K | IsDirectedRelLink I univ ξ K}
  have hlink : ∀ L (h : IsDirectedRelLink I univ ξ L), ∃ K : RelLink I univ ξ, K.1 ∈ 𝓛 ∧
      RelIsotopic I univ ξ K ⟨L, h.1⟩ := fun L h => ⟨⟨L, h.1⟩, h, .refl _⟩
  obtain ⟨F, hF⟩ := exists_map_relSkeinModule o univ ξ R A 𝓛
  obtain ⟨P, hP⟩ := TurnedArcs.exists_leftInverse hE hξ o R A
  obtain ⟨G, hG⟩ := exists_linearMap_directed hξ o R A (mk o univ ξ R A 𝓛)
    (fun L L' hL hL' h => mk_eq_of_relIsotopic o univ ξ R A 𝓛 (L := ⟨L, hL.1⟩) (L' := ⟨L', hL'.1⟩)
      (.rel _ _ h))
    (fun Lp L0 Li hp h0 hi h => mk_skeinTriple_link o univ ξ R A 𝓛 ⟨⟨Lp, hp.1⟩, hlink _ hp⟩
      ⟨⟨L0, h0.1⟩, hlink _ h0⟩ ⟨⟨Li, hi.1⟩, hlink _ hi⟩ h)
    fun L L' hL hL' h => mk_trivialUnion_link o univ ξ R A 𝓛 ⟨⟨L, hL.1⟩, hlink _ hL⟩
      ⟨⟨L', hL'.1⟩, hlink _ hL'⟩ h
  have h : (G ∘ₗ P) ∘ₗ F = LinearMap.id := hom_ext fun L hL =>
    (congrArg (fun x => G (P x)) (hF L hL)).trans
      ((congrArg G (hP L hL.1 hL.2)).trans (hG L hL))
  exact ⟨F, Function.LeftInverse.injective (g := G ∘ₗ P) (DFunLike.congr_fun h), hF⟩

end Directed

section Parity

variable {ξ : Fin 2 → ℝ → W}

/-- On two framed points isotopic links respect the directions or do not respect them together. -/
theorem isDirectedRelLink_iff_of_relIsotopic (hξ : IsFramedPoints I univ ξ)
    {L L' : RelLink I univ ξ} (h : RelIsotopic I univ ξ L L') :
    IsDirectedRelLink I univ ξ L.1 ↔ IsDirectedRelLink I univ ξ L'.1 :=
  iff_of_eq (RelIsotopic.eq_of_forall_relBandIsotopic
    (fun L : RelLink I univ ξ => IsDirectedRelLink I univ ξ L.1) (fun L L' h => by
      obtain ⟨δ, hδ, h1, h2⟩ := RelBandIsotopic.exists_isDirectedRelLink hξ h
      exact propext (isDirectedRelLink_congr hξ hδ h1 h2)) h)

/-- On two framed points a link which does not respect the directions has class zero in the module
of the links which do. -/
theorem mk_eq_zero_of_not_isDirectedRelLink (hξ : IsFramedPoints I univ ξ)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) {L : Set W}
    (h : ¬ IsDirectedRelLink I univ ξ L) :
    mk o univ ξ R A {K | IsDirectedRelLink I univ ξ K} L = 0 :=
  mk_eq_zero o univ ξ R A _ fun _ hK _ _ h' =>
    h ((isDirectedRelLink_iff_of_relIsotopic hξ h').1 hK)

/-- **The two parities.**  On two framed points no isotopy and no skein relation changes the parity
of the half twists.  So the relative skein module is the product of the module of the links that
respect the directions and the module of the others. -/
theorem exists_linearEquiv_prod (hξ : IsFramedPoints I univ ξ) (o : Manifold.Orientation I W)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : RelSkeinModule o univ ξ R A ≃ₗ[R]
        FamilySkeinModule o univ ξ R A {K | IsDirectedRelLink I univ ξ K} ×
          FamilySkeinModule o univ ξ R A {K | ¬ IsDirectedRelLink I univ ξ K},
      ∀ L, (IsDirectedRelLink I univ ξ L → e (RelSkeinModule.mk o univ ξ R A L) =
          (mk o univ ξ R A {K | IsDirectedRelLink I univ ξ K} L, 0)) ∧
        (¬ IsDirectedRelLink I univ ξ L → e (RelSkeinModule.mk o univ ξ R A L) =
          (0, mk o univ ξ R A {K | ¬ IsDirectedRelLink I univ ξ K} L)) := by
  set D : Set (Set W) := {K | IsDirectedRelLink I univ ξ K} with hD
  set D' : Set (Set W) := {K | ¬ IsDirectedRelLink I univ ξ K} with hD'
  have hz : ∀ {L}, ¬ IsDirectedRelLink I univ ξ L → mk o univ ξ R A D L = 0 := fun h =>
    mk_eq_zero_of_not_isDirectedRelLink hξ o R A h
  have hz' : ∀ {L}, IsDirectedRelLink I univ ξ L → mk o univ ξ R A D' L = 0 := fun h =>
    mk_eq_zero o univ ξ R A D' fun K hK hK' hL h' =>
      hK ((isDirectedRelLink_iff_of_relIsotopic hξ h').2 h)
  have hl : ∀ {L} (h : IsRelLink I univ ξ L), IsDirectedRelLink I univ ξ L →
      ∃ K : RelLink I univ ξ, K.1 ∈ D ∧ RelIsotopic I univ ξ K ⟨L, h⟩ := fun h hd =>
    ⟨⟨_, h⟩, hd, .refl _⟩
  have hl' : ∀ {L} (h : IsRelLink I univ ξ L), ¬ IsDirectedRelLink I univ ξ L →
      ∃ K : RelLink I univ ξ, K.1 ∈ D' ∧ RelIsotopic I univ ξ K ⟨L, h⟩ := fun h hd =>
    ⟨⟨_, h⟩, hd, .refl _⟩
  obtain ⟨F, hF, -⟩ := RelSkeinModule.existsUnique_lift o univ ξ R A
    (fun L => (mk o univ ξ R A D L, mk o univ ξ R A D' L))
    (fun L L' h => Prod.ext
      (mk_eq_of_relIsotopic o univ ξ R A D (L := ⟨L, h.isRelLink_left⟩)
        (L' := ⟨L', h.isRelLink_right⟩) (.rel _ _ h))
      (mk_eq_of_relIsotopic o univ ξ R A D' (L := ⟨L, h.isRelLink_left⟩)
        (L' := ⟨L', h.isRelLink_right⟩) (.rel _ _ h)))
    (fun Lp L0 Li h => by
      obtain ⟨δ, hδ, h1⟩ := h.exists_isDirectedRelLink
      have hp := h1 Lp (by simp)
      have e0 := isDirectedRelLink_congr hξ hδ hp (h1 L0 (by simp))
      have ei := isDirectedRelLink_congr hξ hδ hp (h1 Li (by simp))
      by_cases hd : IsDirectedRelLink I univ ξ Lp
      · refine Prod.ext (mk_skeinTriple_link o univ ξ R A D ⟨⟨Lp, h.isRelLink⟩, hl _ hd⟩
          ⟨⟨L0, h.1⟩, hl _ (e0.1 hd)⟩ ⟨⟨Li, h.2.1⟩, hl _ (ei.1 hd)⟩ h) ?_
        simp [hz' hd, hz' (e0.1 hd), hz' (ei.1 hd)]
      · refine Prod.ext ?_ (mk_skeinTriple_link o univ ξ R A D' ⟨⟨Lp, h.isRelLink⟩, hl' _ hd⟩
          ⟨⟨L0, h.1⟩, hl' _ (e0.not.1 hd)⟩ ⟨⟨Li, h.2.1⟩, hl' _ (ei.not.1 hd)⟩ h)
        simp [hz hd, hz (e0.not.1 hd), hz (ei.not.1 hd)])
    fun L L' h => by
      obtain ⟨δ, hδ, hd⟩ := isRelLink_iff_exists_isDirectedRelLink.1 h.1
      obtain ⟨hL, hL', φ, hφ, hN, hφL, rfl⟩ := id h
      have hd' : IsDirectedRelLink I univ (fun i t => ξ i (δ i * t)) (L ∪ φ '' standardAnnulus) :=
        ⟨(isRelLink_redirect_iff hδ).2 hL', Directed.IsRelLink.union_standardAnnulus hd.2 hφ hN hφL⟩
      have e0 := isDirectedRelLink_congr hξ hδ hd hd'
      by_cases hd : IsDirectedRelLink I univ ξ L
      · refine Prod.ext (mk_trivialUnion_link o univ ξ R A D ⟨⟨L, hL⟩, hl _ hd⟩
          ⟨⟨_, hL'⟩, hl _ (e0.1 hd)⟩ h) ?_
        simp [hz' hd, hz' (e0.1 hd)]
      · refine Prod.ext ?_ (mk_trivialUnion_link o univ ξ R A D' ⟨⟨L, hL⟩, hl' _ hd⟩
          ⟨⟨_, hL'⟩, hl' _ (e0.not.1 hd)⟩ h)
        simp [hz hd, hz (e0.not.1 hd)]
  obtain ⟨G, hG⟩ := exists_map_relSkeinModule o univ ξ R A D
  obtain ⟨G', hG'⟩ := exists_map_relSkeinModule o univ ξ R A D'
  have hFd : ∀ L, IsDirectedRelLink I univ ξ L → F (RelSkeinModule.mk o univ ξ R A L) =
      (mk o univ ξ R A D L, 0) := fun L h => by rw [hF L h.1, hz' h]
  have hFd' : ∀ L, ¬ IsDirectedRelLink I univ ξ L → F (RelSkeinModule.mk o univ ξ R A L) =
      (0, mk o univ ξ R A D' L) := fun L h => by
    by_cases hL : IsRelLink I univ ξ L
    · rw [hF L hL, hz h]
    · rw [RelSkeinModule.mk_of_not_isRelLink o univ ξ R A hL, map_zero,
        mk_of_not_isRelLink o univ ξ R A D' hL]
      rfl
  refine ⟨.ofLinearMap F (G.coprod G') (LinearMap.prod_ext (hom_ext fun L hL => ?_)
    (hom_ext fun L hL => ?_)) (LinearMap.ext_on (RelSkeinModule.span_range_mk o univ ξ R A) ?_),
    fun L => ⟨hFd L, hFd' L⟩⟩
  · simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.coprod_apply, map_zero,
      add_zero, hG L hL, hFd L hL, LinearMap.id_apply]
  · simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.coprod_apply, map_zero,
      zero_add, hG' L hL, hFd' L hL, LinearMap.id_apply]
  · rintro _ ⟨L, rfl⟩
    by_cases hd : IsDirectedRelLink I univ ξ L
    · simp only [LinearMap.comp_apply, hFd L hd, LinearMap.coprod_apply, map_zero, add_zero,
        hG L hd, LinearMap.id_apply]
    · simp only [LinearMap.comp_apply, hFd' L hd, LinearMap.coprod_apply, map_zero, zero_add,
        hG' L hd, LinearMap.id_apply]

end Parity

section Functoriality

variable {o : Manifold.Orientation I W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **Functoriality for inclusions** (Przytycki, Proposition 3.9 (a)).  Let `N ⊆ N'` be regions
which agree near the framed points, and let `𝓛'` hold the links of `𝓛` in `N`.  The module of `𝓛` in
`N` maps to the module of `𝓛'` in `N'`, and the class of a link goes to its class. -/
theorem exists_map {N N' : Set W} (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ)
    (hξN : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, N =ᶠ[𝓝 (ξ i t)] N') (R : Type*) [CommRing R] (A : Rˣ)
    {𝓛 𝓛' : Set (Set W)} (h𝓛 : ∀ L ∈ 𝓛, IsRelLink I N ξ L → L ∈ 𝓛') :
    ∃ f : FamilySkeinModule o N ξ R A 𝓛 →ₗ[R] FamilySkeinModule o N' ξ R A 𝓛',
      ∀ L ∈ 𝓛, IsRelLink I N ξ L → f (mk o N ξ R A 𝓛 L) = mk o N' ξ R A 𝓛' L := by
  have hl : ∀ L : Link I N ξ 𝓛, ∃ K : RelLink I N' ξ, K.1 ∈ 𝓛' ∧
      RelIsotopic I N' ξ K ⟨L.1.1, L.1.2.mono hN hξ hξN⟩ := fun ⟨L, K, hK, h⟩ =>
    ⟨⟨K.1, K.2.mono hN hξ hξN⟩, h𝓛 _ hK K.2, h.mono hN hξ hξN⟩
  obtain ⟨F, hF⟩ := exists_lift o N ξ R A 𝓛 (mk o N' ξ R A 𝓛')
    (fun _ _ h => mk_eq_of_relIsotopic o N' ξ R A 𝓛' (h.mono hN hξ hξN))
    (fun Lp L0 Li h => mk_skeinTriple_link o N' ξ R A 𝓛' ⟨_, hl Lp⟩ ⟨_, hl L0⟩ ⟨_, hl Li⟩
      (h.mono hN hξ hξN))
    fun L L' h => mk_trivialUnion_link o N' ξ R A 𝓛' ⟨_, hl L⟩ ⟨_, hl L'⟩ (h.mono hN hξ hξN)
  exact ⟨F, fun L hL h => hF ⟨⟨L, h⟩, ⟨L, h⟩, hL, .refl _⟩⟩

/-- **Functoriality** (Przytycki, Proposition 3.9 (a)).  An orientation-preserving diffeomorphism
`Θ` induces an isomorphism from the module of the family `𝓛` for the framed points `ξ` to that of
the images of its links for the framed points `Θ ∘ ξ`, which sends the class of `L` to the class of
`Θ '' L`. -/
theorem exists_linearEquiv_image (Θ : W ≃ₘ⟮I, I⟯ W) (hΘ : o.Preserves o Θ) (R : Type*) [CommRing R]
    (A : Rˣ) (𝓛 : Set (Set W)) :
    ∃ e : FamilySkeinModule o univ ξ R A 𝓛 ≃ₗ[R]
        FamilySkeinModule o univ (fun i t => Θ (ξ i t)) R A {K | Θ ⁻¹' K ∈ 𝓛},
      ∀ L ∈ 𝓛, e (mk o univ ξ R A 𝓛 L) =
        mk o univ (fun i t => Θ (ξ i t)) R A {K | Θ ⁻¹' K ∈ 𝓛} (Θ '' L) := by
  have key : ∀ (ξ ξ' : Fin k → ℝ → W) (Θ : W ≃ₘ⟮I, I⟯ W) (𝓛 𝓛' : Set (Set W)), o.Preserves o Θ →
      (fun i t => Θ (ξ i t)) = ξ' → (∀ L ∈ 𝓛, Θ '' L ∈ 𝓛') →
      ∃ f : FamilySkeinModule o univ ξ R A 𝓛 →ₗ[R] FamilySkeinModule o univ ξ' R A 𝓛',
        ∀ L ∈ 𝓛, f (mk o univ ξ R A 𝓛 L) = mk o univ ξ' R A 𝓛' (Θ '' L) := by
    rintro ξ _ Θ 𝓛 𝓛' hΘ rfl h𝓛
    have hiso : ∀ {L L' : RelLink I univ ξ}, RelIsotopic I univ ξ L L' →
        RelIsotopic I univ (fun i t => Θ (ξ i t)) ⟨Θ '' L.1, L.2.image_diffeomorph Θ⟩
          ⟨Θ '' L'.1, L'.2.image_diffeomorph Θ⟩ := fun h => by
      induction h with
      | rel _ _ h => exact .rel _ _ (h.image_diffeomorph Θ)
      | refl _ => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    have hl : ∀ L : Link I univ ξ 𝓛, ∃ K : RelLink I univ fun i t => Θ (ξ i t), K.1 ∈ 𝓛' ∧
        RelIsotopic I univ (fun i t => Θ (ξ i t)) K ⟨Θ '' L.1.1, L.1.2.image_diffeomorph Θ⟩ :=
      fun ⟨L, K, hK, h⟩ => ⟨⟨Θ '' K.1, K.2.image_diffeomorph Θ⟩, h𝓛 _ hK, hiso h⟩
    obtain ⟨f, hf⟩ := exists_lift o univ ξ R A 𝓛
      (fun L => mk o univ (fun i t => Θ (ξ i t)) R A 𝓛' (Θ '' L))
      (fun _ _ h => mk_eq_of_relIsotopic o univ _ R A 𝓛' (hiso h))
      (fun Lp L0 Li h => mk_skeinTriple_link o univ _ R A 𝓛' ⟨_, hl Lp⟩ ⟨_, hl L0⟩ ⟨_, hl Li⟩
        (h.image_diffeomorph Θ hΘ))
      fun L L' h => mk_trivialUnion_link o univ _ R A 𝓛' ⟨_, hl L⟩ ⟨_, hl L'⟩
        (h.image_diffeomorph Θ hΘ)
    refine ⟨f, fun L hL => ?_⟩
    by_cases h : IsRelLink I univ ξ L
    · exact hf ⟨⟨L, h⟩, ⟨L, h⟩, hL, .refl _⟩
    · rw [mk_of_not_isRelLink o univ ξ R A 𝓛 h, map_zero, mk_of_not_isRelLink o univ _ R A 𝓛']
      intro h'
      have h1 := h'.image_diffeomorph Θ.symm
      simp only [Diffeomorph.symm_apply_apply, image_image, image_id'] at h1
      exact h h1
  have hpre : ∀ L ∈ 𝓛, Θ '' L ∈ {K | Θ ⁻¹' K ∈ 𝓛} := fun L hL =>
    show Θ ⁻¹' (Θ '' L) ∈ 𝓛 from (Θ.injective.preimage_image L).symm ▸ hL
  have hpre' : ∀ K ∈ {K | Θ ⁻¹' K ∈ 𝓛}, Θ.symm '' K ∈ 𝓛 := fun K hK =>
    (Θ.toEquiv.symm.image_eq_preimage_symm K).symm ▸ hK
  obtain ⟨f, hf⟩ := key ξ _ Θ 𝓛 {K | Θ ⁻¹' K ∈ 𝓛} hΘ rfl hpre
  obtain ⟨g, hg⟩ := key (fun i t => Θ (ξ i t)) ξ Θ.symm {K | Θ ⁻¹' K ∈ 𝓛} 𝓛 hΘ.diffeomorph_symm
    (by simp) hpre'
  refine ⟨.ofLinearMap f g (hom_ext fun K hK => ?_) (hom_ext fun L hL => ?_), hf⟩
  · refine (congrArg f (hg K hK)).trans ((hf _ (hpre' K hK)).trans ?_)
    simp [image_image]
  · refine (congrArg g (hf L hL)).trans ((hg _ (hpre L hL)).trans ?_)
    simp [image_image]

end Functoriality

section FramingTwist

/-- **The framing relation.**  A full twist of the framing in the positive direction multiplies the
class of a link that respects the directions of the framed points by `-A³`. -/
theorem mk_of_isRelFramingTwist (hE : Module.finrank ℝ E = 3) {o : Manifold.Orientation I W} {k : ℕ}
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) (R : Type*) [CommRing R] (A : Rˣ)
    {L L' : Set W} (hL : IsDirectedRelLink I univ ξ L) (hL' : IsDirectedRelLink I univ ξ L')
    (h : IsRelFramingTwist o univ ξ L L') :
    mk o univ ξ R A {K | IsDirectedRelLink I univ ξ K} L' =
      -((A : R) ^ 3 • mk o univ ξ R A {K | IsDirectedRelLink I univ ξ K} L) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  obtain ⟨F, hinj, hF⟩ := exists_injective_directed hE hξ o R A
  apply hinj
  rw [map_neg, map_smul, hF L hL, hF L' hL',
    FurtherNotions.TransverseEnds.mk_eq_neg_pow_three_smul_univ hξ h R A]

end FramingTwist

section Examples

open ColumnBand HalfPlaneBand

attribute [local instance] t2Space_euclideanHalfSpace

/-- The flat half annulus: the points of the closed half-plane at distance between `5 / 8` and
`9 / 8` from the origin. -/
theorem image_halfAnnulusBand : halfAnnulusBand '' bandRect =
    {q : EuclideanHalfSpace 2 × ℝ | 5 / 8 ≤ ‖q.1.1‖ ∧ ‖q.1.1‖ ≤ 9 / 8 ∧ q.2 = 0} := by
  rw [halfAnnulusBand, image_arcBand_bandRect one_pos]
  ext ⟨⟨x, hx⟩, z⟩
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  constructor
  · rintro ⟨hz, t, -, s, hs, h0, h1⟩
    have hr : ‖x‖ = 7 / 8 + s / 4 := by
      refine (pow_left_inj₀ (norm_nonneg _) (by linarith [hs.1]) two_ne_zero).1 ?_
      rw [hn, show x 0 = _ from h0, show x 1 = _ from h1]
      linear_combination (7 / 8 + s / 4) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * t)
    exact ⟨by linarith [hs.1], by linarith [hs.2], hz⟩
  · rintro ⟨h1, h2, hz⟩
    have h1 : 5 / 8 ≤ ‖x‖ := h1
    have h2 : ‖x‖ ≤ 9 / 8 := h2
    have hpos : 0 < ‖x‖ := by linarith
    have hle : |x 1 / ‖x‖| ≤ 1 := by
      rw [abs_div, abs_norm, div_le_one hpos]
      exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 0)]) hpos.le
    have hc : Real.cos (Real.arccos (-(x 1 / ‖x‖))) = -(x 1 / ‖x‖) :=
      Real.cos_arccos (by linarith [(abs_le.1 hle).2]) (by linarith [(abs_le.1 hle).1])
    refine ⟨hz, Real.arccos (-(x 1 / ‖x‖)) / Real.pi, ⟨div_nonneg (Real.arccos_nonneg _)
      Real.pi_pos.le, (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩, 4 * (‖x‖ - 7 / 8),
      ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · have hs : 1 - (-(x 1 / ‖x‖)) ^ 2 = (x 0 / ‖x‖) ^ 2 := by
        field_simp
        linarith
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arccos, hs,
        Real.sqrt_sq (div_nonneg hx hpos.le)]
      show x 0 = _
      field_simp
      ring
    · rw [mul_div_cancel₀ _ Real.pi_ne_zero, hc]
      show x 1 = _
      field_simp
      ring

/-- Two intervals in the boundary plane of the thickened closed half-plane, in coordinates. -/
theorem halfSpacePoints_eq (s : ℝ) : halfSpacePoints s =
    ![fun t => (⟨!₂[0, s * t / 4 - 7 / 8], le_rfl⟩, 0),
      fun t => (⟨!₂[0, t / 4 + 7 / 8], le_rfl⟩, 0)] := by
  funext i t
  fin_cases i <;>
  · refine Prod.ext (Subtype.ext ?_) rfl
    simp [halfSpacePoints, boundaryInterval, pt_val]
    ring

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Four framed points on the faces of a column.  The crossing of two arcs and its two smoothings
satisfy the skein relation in the module of these three links. -/
theorem mk_crossing_column :
    let N : Set (EuclideanSpace ℝ (Fin 3)) := {p | |p 0| ≤ 4 ∧ |p 1| ≤ 4}
    let ξ : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 3) := ![fun t => !₂[4, t / 4, 0],
      fun t => !₂[-t / 4, 4, 0], fun t => !₂[-4, -t / 4, 0], fun t => !₂[t / 4, -4, 0]]
    let F := mk (Manifold.Orientation.euclidean 3) N ξ R A
      {crossingTangle ∩ N, zeroSmoothing ∩ N, inftySmoothing ∩ N}
    F (crossingTangle ∩ N) = (A : R) • F (zeroSmoothing ∩ N) +
      ((A⁻¹ : Rˣ) : R) • F (inftySmoothing ∩ N) := by
  intro N ξ
  have h : facePoints = ξ := by
    funext i t
    fin_cases i <;> simp [ξ, facePoints, xPoint, yPoint]
  rw [← h]
  exact mk_skeinTriple _ _ _ R A _ (by simp) (by simp) (by simp) isRelSkeinTriple_column

/-- Two framed points in the boundary plane of the thickened half-plane.  The flat half annulus over
them has a class which is not zero when both are directed towards increasing `y`, and its class is
zero when one of them is reversed. -/
theorem mk_halfAnnulus_ne_zero [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (o : Manifold.Orientation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :
    let ξ : ℝ → Fin 2 → ℝ → EuclideanHalfSpace 2 × ℝ := fun s =>
      ![fun t => (⟨!₂[0, s * t / 4 - 7 / 8], le_rfl⟩, 0),
        fun t => (⟨!₂[0, t / 4 + 7 / 8], le_rfl⟩, 0)]
    let L : Set (EuclideanHalfSpace 2 × ℝ) := {q | 5 / 8 ≤ ‖q.1.1‖ ∧ ‖q.1.1‖ ≤ 9 / 8 ∧ q.2 = 0}
    let F := fun s => mk o univ (ξ s) R A
      {K | IsDirectedRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (ξ s) K}
    F 1 L ≠ 0 ∧ F (-1) L = 0 := by
  intro ξ L
  have hξ : halfSpacePoints = ξ := funext halfSpacePoints_eq
  have hL : halfAnnulusBand '' bandRect = L := image_halfAnnulusBand
  rw [← hξ, ← hL]
  exact ⟨mk_ne_zero _ _ _ R A _ hA isDirectedRelLink_halfAnnulus.1 isDirectedRelLink_halfAnnulus,
    mk_eq_zero_of_not_isDirectedRelLink (isFramedPoints_halfSpacePoints (by norm_num)) o R A
      not_isDirectedRelLink_halfAnnulus_reversed⟩

/-- Over two framed points in the boundary plane of the thickened half-plane the links that respect
the directions do not span the relative skein module: a band with one half twist more does not lie
in their part. -/
theorem not_surjective_directed [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (o : Manifold.Orientation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :
    let ξ : Fin 2 → ℝ → EuclideanHalfSpace 2 × ℝ := ![fun t => (⟨!₂[0, t / 4 - 7 / 8], le_rfl⟩, 0),
      fun t => (⟨!₂[0, t / 4 + 7 / 8], le_rfl⟩, 0)]
    let 𝓛 : Set (Set (EuclideanHalfSpace 2 × ℝ)) :=
      {K | IsDirectedRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ K}
    ∀ F : FamilySkeinModule o univ ξ R A 𝓛 →ₗ[R] RelSkeinModule o univ ξ R A,
      (∀ L ∈ 𝓛, F (mk o univ ξ R A 𝓛 L) = RelSkeinModule.mk o univ ξ R A L) →
      ¬ Function.Surjective F := by
  intro ξ
  have hξ : halfSpacePoints 1 = ξ := by simp only [halfSpacePoints_eq, one_mul, ξ]
  rw [← hξ]
  intro 𝓛 F hF hs
  obtain ⟨e, he⟩ := exists_linearEquiv_prod (isFramedPoints_halfSpacePoints abs_one) o R A
  obtain ⟨x, hx⟩ := hs (RelSkeinModule.mk o univ (halfSpacePoints 1) R A (parityBand '' bandRect))
  have h0 : LinearMap.snd R _ _ ∘ₗ e.toLinearMap ∘ₗ F = 0 := hom_ext fun L hL =>
    (congrArg (fun y => (e y).2) (hF L hL)).trans (congrArg Prod.snd ((he L).1 hL))
  refine mk_ne_zero o univ (halfSpacePoints 1) R A
    {K | ¬ IsDirectedRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (halfSpacePoints 1) K} hA
    isRelLink_parityBand.1 isRelLink_parityBand.2 ?_
  exact (congrArg Prod.snd ((he _).2 isRelLink_parityBand.2)).symm.trans
    ((congrArg (fun y => (e y).2) hx).symm.trans (DFunLike.congr_fun h0 x))

/-- Two framed points on the faces of a slab.  In the module of the straight band alone each flat
band around the graph of a smooth function has the same class, which is not zero. -/
theorem mk_band [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h0 : f (-4) = 0) (h1 : f 4 = 0) :
    let K : (ℝ → ℝ) → Set (EuclideanSpace ℝ (Fin 3)) := fun f =>
      {p | |p 0| ≤ 4 ∧ |p 1 - f (p 0)| ≤ 1 / 4 ∧ p 2 = 0}
    let F := mk (Manifold.Orientation.euclidean 3) {p | |p 0| ≤ 4}
      ![fun t => !₂[-4, -t / 4, 0], fun t => !₂[4, t / 4, 0]] R A {K 0}
    F (K f) = F (K 0) ∧ F (K 0) ≠ 0 :=
  ⟨(mk_eq_of_relIsotopic _ _ _ R A _ (L := ⟨_, isRelLink_band_zero⟩)
      (L' := ⟨_, isRelLink_band hf h0 h1⟩)
      (relIsotopic_band contDiff_const rfl rfl hf h0 h1 _ _)).symm,
    mk_ne_zero _ _ _ R A _ hA isRelLink_band_zero rfl⟩

end Examples

end Supplements.FamilySkein
