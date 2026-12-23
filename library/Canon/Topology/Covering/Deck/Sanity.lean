import Canon.Topology.Covering.Deck
import Canon.Topology.Covering.Deck.Widening.Agreement
import Canon.Lemmas.Topology.CirclePower
import Canon.Lemmas.Topology.CirclePower.Core
import Canon.Lemmas.Topology.UnequalSheets
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.Perm
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Tests for deck transformations and the category of coverings

Tests for `deckTransformations`, `TopCat.Covering.DeckGroup` and `TopCat.Covering`: the two
coverings of the circle named by the source (the helix `ℝ → S¹` and the `n`-sheeted covering
`z ↦ zⁿ`), degenerate cases, rigidity of deck transformations and of morphisms of connected
coverings, and the comparison of the two forms of the deck group.
-/

namespace DeckTransformationsSanity

open CategoryTheory Topology

universe u

section Unbundled

variable {E X : Type*} [TopologicalSpace E]

/-- A homeomorphism `f` of `E` is a deck transformation of `p` exactly when `p (f e) = p e` for
every point `e`. -/
theorem mem_deckTransformations_iff {p : E → X} {f : E ≃ₜ E} :
    f ∈ deckTransformations p ↔ ∀ e, p (f e) = p e :=
  funext_iff

/-- A homeomorphism `f` of `E` is a deck transformation of `p` exactly when it sends each fibre
`p⁻¹(x)` into itself. -/
theorem mem_deckTransformations_iff_mapsTo {p : E → X} {f : E ≃ₜ E} :
    f ∈ deckTransformations p ↔ ∀ x, Set.MapsTo f (p ⁻¹' {x}) (p ⁻¹' {x}) := by
  rw [mem_deckTransformations_iff]
  exact ⟨fun h x e he ↦ (h e).trans he, fun h e ↦ h (p e) rfl⟩

/-- A deck transformation sends each fibre onto itself, not merely into it. -/
theorem image_fibre_eq {p : E → X} {f : E ≃ₜ E} (hf : f ∈ deckTransformations p) (x : X) :
    f '' (p ⁻¹' {x}) = p ⁻¹' {x} := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 (mem_deckTransformations_iff_mapsTo.1 hf x))
    fun e he ↦ ⟨f.symm e, ?_, f.apply_symm_apply e⟩
  exact mem_deckTransformations_iff_mapsTo.1 ((deckTransformations p).inv_mem hf) x he

/-- The product of the deck group is composition of maps, the unit is the identity map. -/
theorem coe_mul_apply {p : E → X} (f g : deckTransformations p) (e : E) :
    ((f * g : deckTransformations p) : E ≃ₜ E) e = (f : E ≃ₜ E) ((g : E ≃ₜ E) e) ∧
      ((1 : deckTransformations p) : E ≃ₜ E) e = e :=
  ⟨rfl, rfl⟩

/-- Degenerate case: an injective map, for instance a homeomorphism as a one-sheeted covering,
has no deck transformation but the identity. -/
theorem deckTransformations_eq_bot {p : E → X} (hp : Function.Injective p) :
    deckTransformations p = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun f hf ↦ ?_
  ext e
  exact hp (mem_deckTransformations_iff.1 hf e)

/-- Degenerate case: over a one-point base every homeomorphism of the total space is a deck
transformation. -/
theorem deckTransformations_const (x : X) : deckTransformations (fun _ : E ↦ x) = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun _ ↦ rfl

/-- Rigidity: two deck transformations of a covering with connected total space that agree at
one point are equal. -/
theorem eq_of_apply_eq [TopologicalSpace X] [PreconnectedSpace E] {p : E → X}
    (hp : IsCoveringMap p) {f g : E ≃ₜ E} (hf : f ∈ deckTransformations p)
    (hg : g ∈ deckTransformations p) (e : E) (h : f e = g e) : f = g := by
  have hfg : p ∘ f = p ∘ g := hf.trans hg.symm
  exact Homeomorph.ext (congrFun (hp.eq_of_comp_eq f.continuous g.continuous hfg e h))

/-- The deck group of a covering with connected total space acts freely: a deck transformation
with a fixed point is the identity. -/
theorem eq_one_of_apply_eq [TopologicalSpace X] [PreconnectedSpace E] {p : E → X}
    (hp : IsCoveringMap p) {f : E ≃ₜ E} (hf : f ∈ deckTransformations p) (e : E) (h : f e = e) :
    f = 1 :=
  eq_of_apply_eq hp hf (deckTransformations p).one_mem e h

/-- The isomorphisms of `p` with itself over the base are the deck transformations of `p`: the
two forms carry the same homeomorphisms of the total space. -/
def coveringIsoEquivDeckTransformations (p : E → X) : CoveringIso p p ≃ deckTransformations p where
  toFun f := ⟨f.toHomeomorph, funext f.proj_apply'⟩
  invFun f := ⟨f.1, fun e ↦ congrFun f.2 e⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Under this identification the composite of two isomorphisms over the base is the product of
the deck transformations, the first map on the right. -/
theorem coveringIsoEquivDeckTransformations_trans (p : E → X) (f g : CoveringIso p p) :
    coveringIsoEquivDeckTransformations p (f.trans g) =
      coveringIsoEquivDeckTransformations p g * coveringIsoEquivDeckTransformations p f :=
  rfl

/-- An isomorphism over the base carries each fibre of the first map into the fibre of the
second map over the same point. -/
theorem coveringIso_mapsTo_fibre {E' : Type*} [TopologicalSpace E'] {p : E → X} {p' : E' → X}
    (f : CoveringIso p p') (x : X) : Set.MapsTo f.toHomeomorph (p ⁻¹' {x}) (p' ⁻¹' {x}) :=
  fun e he ↦ (f.proj_apply' e).trans he

/-- Maps with different images have no isomorphism over the base: the identity of the two-point
space is not isomorphic over it to a constant map. -/
theorem isEmpty_coveringIso_id_const :
    IsEmpty (CoveringIso (id : Bool → Bool) (fun _ : Bool ↦ true)) :=
  ⟨fun f ↦ Bool.noConfusion (f.proj_apply' false)⟩

end Unbundled

section Helix

open Real

/-- The helix covering `t ↦ exp (i t)` of the circle: the translations of the line by integer
multiples of `2π` are deck transformations. -/
theorem addRight_mem_deckTransformations_exp (n : ℤ) :
    Homeomorph.addRight (n * (2 * π)) ∈ deckTransformations (Circle.exp : ℝ → Circle) := by
  refine mem_deckTransformations_iff.2 fun t ↦ ?_
  rw [Homeomorph.coe_addRight, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- The deck transformations of the helix covering are exactly the translations of the line by
integer multiples of `2π`. -/
theorem mem_deckTransformations_exp_iff {f : ℝ ≃ₜ ℝ} :
    f ∈ deckTransformations (Circle.exp : ℝ → Circle) ↔
      ∃ n : ℤ, f = Homeomorph.addRight (n * (2 * π)) := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have h0 : Circle.exp (f 0) = 1 := by
      rw [mem_deckTransformations_iff.1 hf 0, Circle.exp_zero]
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h0
    refine ⟨n, eq_of_apply_eq Circle.isCoveringMap_exp hf
      (addRight_mem_deckTransformations_exp n) 0 ?_⟩
    simp only [hn, Homeomorph.coe_addRight, zero_add]
  · rintro ⟨n, rfl⟩
    exact addRight_mem_deckTransformations_exp n

/-- The translation of the line by `1` is a homeomorphism that is not a deck transformation of
the helix covering: it rotates the circle instead of covering its identity. -/
theorem addRight_one_notMem_deckTransformations_exp :
    Homeomorph.addRight (1 : ℝ) ∉ deckTransformations (Circle.exp : ℝ → Circle) := by
  intro h
  have h0 := mem_deckTransformations_iff.1 h 0
  simp only [Homeomorph.coe_addRight, zero_add, Circle.exp_zero] at h0
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h0
  have hpi := Real.two_le_pi
  rcases lt_trichotomy n 0 with hlt | rfl | hgt
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    nlinarith
  · simp at hn
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
    nlinarith

/-- The reflection `t ↦ -t` of the line is not a deck transformation of the helix covering. -/
theorem neg_notMem_deckTransformations_exp :
    Homeomorph.neg ℝ ∉ deckTransformations (Circle.exp : ℝ → Circle) := by
  intro h
  obtain ⟨n, hn⟩ := mem_deckTransformations_exp_iff.1 h
  have h0 := congrArg (fun f : ℝ ≃ₜ ℝ ↦ f 0) hn
  have h1 := congrArg (fun f : ℝ ≃ₜ ℝ ↦ f 1) hn
  simp only [Homeomorph.coe_neg, Homeomorph.coe_addRight, neg_zero, zero_add] at h0 h1
  rw [← h0] at h1
  norm_num at h1

/-- The deck group of the helix covering is infinite cyclic. -/
theorem nonempty_int_mulEquiv_deckTransformations_exp :
    Nonempty (Multiplicative ℤ ≃* deckTransformations (Circle.exp : ℝ → Circle)) := by
  let φ : Multiplicative ℤ →* deckTransformations (Circle.exp : ℝ → Circle) :=
    { toFun := fun n ↦ ⟨Homeomorph.addRight (n.toAdd * (2 * π)),
        addRight_mem_deckTransformations_exp n.toAdd⟩
      map_one' := by
        apply Subtype.ext
        ext t
        simp
      map_mul' := fun m n ↦ by
        apply Subtype.ext
        ext t
        simp only [toAdd_mul, Int.cast_add, Homeomorph.coe_addRight, Subgroup.coe_mul,
          Homeomorph.mul_apply]
        ring }
  refine ⟨MulEquiv.ofBijective φ ⟨fun m n h ↦ ?_, fun f ↦ ?_⟩⟩
  · have h0 := congrArg (fun f : deckTransformations (Circle.exp : ℝ → Circle) ↦
      (f : ℝ ≃ₜ ℝ) 0) h
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Homeomorph.coe_addRight, zero_add] at h0
    have h2 : (m.toAdd : ℝ) = n.toAdd :=
      mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) h0
    exact Multiplicative.toAdd.injective (by exact_mod_cast h2)
  · obtain ⟨n, hn⟩ := mem_deckTransformations_exp_iff.1 f.2
    exact ⟨Multiplicative.ofAdd n, Subtype.ext hn.symm⟩

/-- The helix covering is normal: two points of the line over the same point of the circle differ
by a translation by an integer multiple of `2π`. -/
theorem isNormalCovering_exp : IsNormalCovering (Circle.exp : ℝ → Circle) := by
  refine ⟨Circle.isCoveringMap_exp, fun e e' h ↦ ?_⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h.symm
  refine ⟨_, addRight_mem_deckTransformations_exp n, ?_⟩
  simp only [Homeomorph.coe_addRight]
  exact hn.symm

/-- The inclusion of a point in the real line is not a normal covering, although its only fibre
is a single point on which the identity acts transitively: it is not a covering map. -/
theorem not_isNormalCovering_const : ¬ IsNormalCovering (fun _ : PUnit.{1} ↦ (0 : ℝ)) := by
  intro h
  have hopen : IsOpen (Set.range fun _ : PUnit.{1} ↦ (0 : ℝ)) :=
    h.isCoveringMap.isOpenMap.isOpen_range
  rw [Set.range_const] at hopen
  exact not_isOpen_singleton (0 : ℝ) hopen

/-- The inclusion of the open half line in the line is not a normal covering. It is a local
homeomorphism with at most one point in each fibre, but no covering map. -/
theorem not_isNormalCovering_val_Ioi :
    IsLocalHomeomorph ((↑) : Set.Ioi (0 : ℝ) → ℝ) ∧
      ¬ IsNormalCovering ((↑) : Set.Ioi (0 : ℝ) → ℝ) := by
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  refine ⟨isOpen_Ioi.isOpenEmbedding_subtypeVal.isLocalHomeomorph, fun h ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, h0⟩ := TopCat.Covering.surjective_of_isCoveringMap h.isCoveringMap 0
  exact (Set.mem_Ioi.1 hx).ne' h0

end Helix

section Power

/-- The `n`-th power map of the circle is a covering map for `n ≥ 1`, the `n`-sheeted covering of
the circle by itself. -/
theorem isCoveringMap_pow {n : ℕ} (hn : n ≠ 0) : IsCoveringMap (fun z : Circle ↦ z ^ n) := by
  have h := Circle.isCoveringMap_zpow_natCast (Nat.pos_of_ne_zero hn)
  simpa only [zpow_natCast] using h

/-- The rotation of the circle by `ζ` is a deck transformation of `z ↦ zⁿ` exactly when `ζ` is an
`n`-th root of unity. -/
theorem mulLeft_mem_deckTransformations_pow_iff (n : ℕ) (ζ : Circle) :
    Homeomorph.mulLeft ζ ∈ deckTransformations (fun z : Circle ↦ z ^ n) ↔ ζ ^ n = 1 := by
  rw [mem_deckTransformations_iff]
  refine ⟨fun h ↦ ?_, fun h z ↦ ?_⟩
  · simpa using h 1
  · rw [Homeomorph.coe_mulLeft, mul_pow, h, one_mul]

/-- The deck transformations of the `n`-sheeted covering `z ↦ zⁿ` of the circle are exactly the
rotations by the `n`-th roots of unity. -/
theorem mem_deckTransformations_pow_iff {n : ℕ} (hn : n ≠ 0) {f : Circle ≃ₜ Circle} :
    f ∈ deckTransformations (fun z : Circle ↦ z ^ n) ↔
      ∃ ζ : Circle, ζ ^ n = 1 ∧ f = Homeomorph.mulLeft ζ := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have h1 : f 1 ^ n = 1 := by simpa using mem_deckTransformations_iff.1 hf 1
    refine ⟨f 1, h1, eq_of_apply_eq (isCoveringMap_pow hn) hf
      ((mulLeft_mem_deckTransformations_pow_iff n _).2 h1) 1 ?_⟩
    simp only [Homeomorph.coe_mulLeft, mul_one]
  · rintro ⟨ζ, hζ, rfl⟩
    exact (mulLeft_mem_deckTransformations_pow_iff n ζ).2 hζ

/-- The `n`-sheeted covering `z ↦ zⁿ` of the circle has exactly `n` deck transformations. -/
theorem natCard_deckTransformations_pow {n : ℕ} (hn : n ≠ 0) :
    Nat.card (deckTransformations (fun z : Circle ↦ z ^ n)) = n := by
  have hmem (f : deckTransformations (fun z : Circle ↦ z ^ n)) :
      (f : Circle ≃ₜ Circle) 1 ∈ (fun z : Circle ↦ z ^ (n : ℤ)) ⁻¹' {1} := by
    have h1 := mem_deckTransformations_iff.1 f.2 1
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, zpow_natCast, one_pow] using h1
  refine (Nat.card_congr (Equiv.ofBijective (fun f ↦ ⟨(f : Circle ≃ₜ Circle) 1, hmem f⟩)
    ⟨fun f g h ↦ ?_, ?_⟩)).trans (Circle.card_zpow_preimage (Nat.pos_of_ne_zero hn) 1)
  · exact Subtype.ext
      (eq_of_apply_eq (isCoveringMap_pow hn) f.2 g.2 1 (congrArg Subtype.val h))
  · rintro ⟨ζ, hζ⟩
    have hζ' : ζ ^ n = 1 := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, zpow_natCast] using hζ
    refine ⟨⟨Homeomorph.mulLeft ζ, (mulLeft_mem_deckTransformations_pow_iff n ζ).2 hζ'⟩,
      Subtype.ext ?_⟩
    change ζ * 1 = ζ
    rw [mul_one]

/-- The two-sheeted covering `z ↦ z²` of the circle has two deck transformations, the identity
and the antipodal map `z ↦ -z`. -/
theorem mem_deckTransformations_sq_iff {f : Circle ≃ₜ Circle} :
    f ∈ deckTransformations (fun z : Circle ↦ z ^ 2) ↔
      f = 1 ∨ f = Homeomorph.mulLeft (-1) := by
  rw [mem_deckTransformations_pow_iff two_ne_zero]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    have h : (ζ : ℂ) ^ 2 = 1 := by rw [← Circle.coe_pow, hζ, Circle.coe_one]
    rcases sq_eq_one_iff.1 h with h1 | h1
    · left
      have : ζ = 1 := Circle.ext h1
      subst this
      ext z
      simp
    · right
      have : ζ = -1 := Circle.ext (by rw [h1, Circle.coe_neg, Circle.coe_one])
      rw [this]
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow 2, by ext z; simp⟩
    · exact ⟨-1, by simp, rfl⟩

/-- Non-example: two circles over one, by the identity and by squaring, form a covering that is not
normal. -/
theorem not_isNormalCovering_unequalSheets :
    IsCoveringMap (Sum.elim id fun z : Circle ↦ z ^ 2) ∧
      ¬ IsNormalCovering (Sum.elim id fun z : Circle ↦ z ^ 2) :=
  ⟨Circle.isCoveringMap_sumElim_sq, fun h ↦
    Circle.not_exists_deck_sumElim_sq (h.exists_deck (Sum.inl 1) (Sum.inr 1) (by simp))⟩

/-- Two circles, the first covered by these two unequal sheets and the second by itself: a
covering of the two circles. -/
theorem isCoveringMap_sumMap_unequalSheets :
    IsCoveringMap (Sum.map (Sum.elim id fun z : Circle ↦ z ^ 2) (id : Circle → Circle)) :=
  isLocalHomeomorph_iff_isCoveringMap.1 (Manifold.isLocalHomeomorph_sumElim
    (IsOpenEmbedding.inl.isLocalHomeomorph.comp Circle.isCoveringMap_sumElim_sq.isLocalHomeomorph)
    IsOpenEmbedding.inr.isLocalHomeomorph)

/-- Non-example: the deck transformations of that covering act transitively on the fibres over the
second circle, which are single points, but not on those over the first. It is not normal. -/
theorem not_isNormalCovering_sumMap_unequalSheets :
    ¬ IsNormalCovering (Sum.map (Sum.elim id fun z : Circle ↦ z ^ 2) (id : Circle → Circle)) := by
  intro h
  obtain ⟨f, hf, hf1⟩ := h.exists_deck (.inl (.inl 1)) (.inl (.inr 1)) (by simp)
  have hl (f : (Circle ⊕ Circle) ⊕ Circle ≃ₜ (Circle ⊕ Circle) ⊕ Circle)
      (hf : f ∈ deckTransformations
        (Sum.map (Sum.elim id fun z : Circle ↦ z ^ 2) (id : Circle → Circle))) (x) :
      ∃ y, f (.inl x) = .inl y := by
    have := mem_deckTransformations_iff.1 hf (.inl x)
    cases hy : f (.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr y => rw [hy] at this; cases this
  choose g hg using hl f hf
  choose k hk using hl f.symm ((deckTransformations _).inv_mem hf)
  refine Circle.not_exists_deck_sumElim_sq ⟨⟨⟨g, k, fun x ↦ ?_, fun x ↦ ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · apply Sum.inl_injective (β := Circle)
    rw [← hk, ← hg, f.symm_apply_apply]
  · apply Sum.inl_injective (β := Circle)
    rw [← hg, ← hk, f.apply_symm_apply]
  · change Continuous g
    rw [(IsEmbedding.inl (X := Circle ⊕ Circle) (Y := Circle)).continuous_iff]
    exact (f.continuous.comp continuous_inl).congr hg
  · change Continuous k
    rw [(IsEmbedding.inl (X := Circle ⊕ Circle) (Y := Circle)).continuous_iff]
    exact (f.symm.continuous.comp continuous_inl).congr hk
  · refine mem_deckTransformations_iff.2 fun e ↦ ?_
    have := mem_deckTransformations_iff.1 hf (.inl e)
    rw [hg] at this
    exact Sum.inl_injective this
  · exact Sum.inl_injective ((hg _).symm.trans hf1)

end Power

section DeckGroup

open TopCat

variable {E B : TopCat.{u}}

/-- An element of the categorical deck group of `p` is a map of the total space that commutes with
`p`. -/
theorem deckGroup_hom_left_comp (p : E ⟶ B) (g : Covering.DeckGroup p) : g.hom.left ≫ p = p :=
  Over.w g.hom

/-- The product in the categorical deck group is composition of maps, the unit is the identity
map. -/
theorem deckGroup_mul_apply (p : E ⟶ B) (g g' : Covering.DeckGroup p) (e : E) :
    (g * g').hom.left e = g.hom.left (g'.hom.left e) ∧
      (1 : Covering.DeckGroup p).hom.left e = e :=
  ⟨rfl, rfl⟩

/-- The two forms of the deck group agree: the categorical deck group of a continuous map `p` is
isomorphic to the group of deck transformations of `p`, by sending an automorphism of `p` over the
base to its underlying homeomorphism of the total space. -/
theorem nonempty_deckGroup_mulEquiv (p : E ⟶ B) :
    Nonempty {φ : Covering.DeckGroup p ≃* deckTransformations (p.hom : E → B) //
      ∀ (g : Covering.DeckGroup p) (e : E), (φ g : E ≃ₜ E) e = g.hom.left e} := by
  let φ : Covering.DeckGroup p ≃* deckTransformations (p.hom : E → B) :=
    { toFun := fun g ↦ ⟨TopCat.homeoOfIso ((Over.forget B).mapIso g),
        funext fun e ↦ ConcreteCategory.congr_hom (Over.w g.hom) e⟩
      invFun := fun f ↦ Over.isoMk (TopCat.isoOfHomeo f.1) (by
        ext e
        exact congrFun f.2 e)
      left_inv := fun g ↦ by
        ext e
        rfl
      right_inv := fun f ↦ by
        apply Subtype.ext
        ext e
        rfl
      map_mul' := fun g g' ↦ by
        apply Subtype.ext
        ext e
        rfl }
  exact ⟨⟨φ, fun g e ↦ rfl⟩⟩

/-- Degenerate case: the identity map, as a one-sheeted covering, has trivial deck group. -/
theorem subsingleton_deckGroup_id (B : TopCat.{u}) :
    Subsingleton (Covering.DeckGroup (𝟙 B)) := by
  refine ⟨fun g g' ↦ ?_⟩
  have h (k : Covering.DeckGroup (𝟙 B)) : k.hom.left = 𝟙 B := by
    have := Over.w k.hom
    simpa using this
  apply Aut.ext
  apply Over.OverMorphism.ext
  rw [h g, h g']

/-- The trivial two-sheeted covering of a point has a deck group of order two: the identity and
the exchange of the two sheets. -/
theorem natCard_deckGroup_bool :
    Nat.card (Covering.DeckGroup (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit.{1}))) = 2 := by
  obtain ⟨φ, -⟩ := nonempty_deckGroup_mulEquiv
    (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit.{1}))
  have htop : deckTransformations (fun _ : Bool ↦ PUnit.unit.{1}) = ⊤ :=
    deckTransformations_const _
  let ψ : (Bool ≃ₜ Bool) ≃ Equiv.Perm Bool :=
    { toFun := Homeomorph.toEquiv
      invFun := Homeomorph.ofDiscrete
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr φ.toEquiv]
  change Nat.card (deckTransformations (fun _ : Bool ↦ PUnit.unit.{1})) = 2
  rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr ψ, Nat.card_eq_fintype_card,
    Fintype.card_perm]
  rfl

/-- The categorical deck group of the helix covering of the circle is infinite cyclic. -/
theorem nonempty_int_mulEquiv_deckGroup_exp :
    Nonempty (Multiplicative ℤ ≃* Covering.DeckGroup (TopCat.ofHom Circle.exp)) := by
  obtain ⟨φ, -⟩ := nonempty_deckGroup_mulEquiv (TopCat.ofHom Circle.exp)
  obtain ⟨ψ⟩ := nonempty_int_mulEquiv_deckTransformations_exp
  exact ⟨ψ.trans φ.symm⟩

end DeckGroup

section Covering

open TopCat

attribute [local instance] Circle.locallyPathConnectedSpace

variable {B : TopCat.{u}} [ConnectedSpace B] [LocallyPathConnectedSpace B]

/-- The identity map of a space is a covering map. -/
theorem isCoveringMap_id (X : Type*) [TopologicalSpace X] : IsCoveringMap (id : X → X) :=
  IsCoveringMap.mk id (fun _ ↦ PUnit.{1})
    (fun _ ↦
      { toOpenPartialHomeomorph := (Homeomorph.prodPUnit.{_, 0} X).symm.toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := rfl
        target_eq := by simp
        proj_toFun := fun _ _ ↦ rfl })
    fun _ ↦ Set.mem_univ _

/-- The identity of `B`, the one-sheeted covering, is an object of `Cov(B)`. -/
theorem nonempty_covering_id :
    Nonempty {X : Covering B // X.obj = Over.mk (𝟙 B)} :=
  ⟨⟨⟨Over.mk (𝟙 B), isCoveringMap_id B, (inferInstance : ConnectedSpace B)⟩, rfl⟩⟩

/-- The helix covering `ℝ → S¹` is an object of `Cov(S¹)`. -/
theorem nonempty_covering_exp :
    Nonempty {X : Covering (TopCat.of Circle) // X.obj = Over.mk (TopCat.ofHom Circle.exp)} :=
  ⟨⟨⟨Over.mk (TopCat.ofHom Circle.exp), Circle.isCoveringMap_exp,
    (inferInstance : ConnectedSpace ℝ)⟩, rfl⟩⟩

/-- The `n`-sheeted covering `z ↦ zⁿ` of the circle, `n ≥ 1`, is an object of `Cov(S¹)`. -/
theorem nonempty_covering_pow {n : ℕ} (hn : n ≠ 0) :
    Nonempty {X : Covering (TopCat.of Circle) //
      X.obj = Over.mk (TopCat.ofHom ⟨fun z : Circle ↦ z ^ n, continuous_pow n⟩)} :=
  ⟨⟨⟨Over.mk (TopCat.ofHom ⟨fun z : Circle ↦ z ^ n, continuous_pow n⟩), isCoveringMap_pow hn,
    (inferInstance : ConnectedSpace Circle)⟩, rfl⟩⟩

/-- The trivial two-sheeted covering `B × {0, 1} → B` is a covering map but not an object of
`Cov(B)`: its total space is not connected. -/
theorem isEmpty_covering_fst_bool :
    IsEmpty {X : Covering B //
      X.obj = Over.mk (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ : TopCat.of (B × Bool) ⟶ B)} := by
  refine ⟨fun ⟨⟨_, _, hconn⟩, h⟩ ↦ ?_⟩
  subst h
  have hconn' : ConnectedSpace (B × Bool) := hconn
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  have hsub := ((isPreconnected_univ (α := B × Bool)).image Prod.snd
    continuous_snd.continuousOn).subsingleton
  exact Bool.noConfusion (hsub ⟨(b, true), trivial, rfl⟩ ⟨(b, false), trivial, rfl⟩)

/-- The inclusion of a point in the real line has connected total space but is not a covering
map, so it is not an object of `Cov(ℝ)`. -/
theorem isEmpty_covering_const_real :
    IsEmpty {X : Covering (TopCat.of ℝ) //
      X.obj = Over.mk (TopCat.ofHom (ContinuousMap.const PUnit.{1} (0 : ℝ)))} := by
  refine ⟨fun ⟨⟨_, hcov, _⟩, h⟩ ↦ ?_⟩
  subst h
  have hopen : IsOpen (Set.range fun _ : PUnit.{1} ↦ (0 : ℝ)) := hcov.isOpenMap.isOpen_range
  rw [Set.range_const] at hopen
  exact not_isOpen_singleton (0 : ℝ) hopen

/-- The empty covering `∅ → B` is a covering map but not an object of `Cov(B)`: the empty space
is not connected. -/
theorem isEmpty_covering_pempty :
    IsEmpty {X : Covering B //
      X.obj = Over.mk (TopCat.ofHom ⟨PEmpty.elim, continuous_of_discreteTopology⟩ :
        TopCat.of PEmpty.{u + 1} ⟶ B)} := by
  refine ⟨fun ⟨⟨_, _, hconn⟩, h⟩ ↦ ?_⟩
  subst h
  have hconn' : ConnectedSpace PEmpty.{u + 1} := hconn
  exact (inferInstance : Nonempty PEmpty.{u + 1}).elim PEmpty.elim

/-- The total space of an object of `Cov(B)` is locally path connected. -/
theorem locallyPathConnectedSpace_left (X : Covering B) : LocallyPathConnectedSpace X.obj.left :=
  Covering.locallyPathConnectedSpace_left X

/-- The projection of an object of `Cov(B)` is surjective. -/
theorem surjective_hom (X : Covering B) : Function.Surjective X.obj.hom :=
  Covering.surjective_hom X

/-- A morphism of `Cov(B)` is a continuous map of the total spaces that commutes with the
projections to `B`. -/
theorem hom_left_comp {X Y : Covering B} (f : X ⟶ Y) : f.hom.left ≫ Y.obj.hom = X.obj.hom :=
  Over.w f.hom

/-- Every continuous map of the total spaces that commutes with the projections is a morphism of
`Cov(B)`, in exactly one way. -/
theorem existsUnique_hom {X Y : Covering B} (g : X.obj.left ⟶ Y.obj.left)
    (h : g ≫ Y.obj.hom = X.obj.hom) : ∃! f : X ⟶ Y, f.hom.left = g := by
  refine ⟨ObjectProperty.homMk (Over.homMk g h), rfl, fun f hf ↦ ?_⟩
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact hf

/-- Morphisms of `Cov(B)` compose as maps, and the identity morphism is the identity map. -/
theorem comp_left_apply {X Y Z : Covering B} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.obj.left) :
    (f ≫ g).hom.left x = g.hom.left (f.hom.left x) ∧ (𝟙 X : X ⟶ X).hom.left x = x :=
  ⟨rfl, rfl⟩

/-- Rigidity: two morphisms of connected coverings that agree at one point are equal. -/
theorem hom_ext_of_apply_eq {X Y : Covering B} (f g : X ⟶ Y) (x : X.obj.left)
    (h : f.hom.left x = g.hom.left x) : f = g := by
  have hX : ConnectedSpace X.obj.left := X.property.2
  have hfg : (Y.obj.hom : Y.obj.left → B) ∘ f.hom.left = Y.obj.hom ∘ g.hom.left := by
    ext e
    exact (ConcreteCategory.congr_hom (Over.w f.hom) e).trans
      (ConcreteCategory.congr_hom (Over.w g.hom) e).symm
  have key := Y.property.1.eq_of_comp_eq f.hom.left.hom.continuous g.hom.left.hom.continuous
    hfg x h
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  ext e
  exact congrFun key e

/-- The identity covering is a terminal object of `Cov(B)`: every connected covering has exactly
one morphism to it, its projection. -/
theorem nonempty_unique_hom_id (X Y : Covering B) (hY : Y.obj = Over.mk (𝟙 B)) :
    Nonempty (Unique (X ⟶ Y)) := by
  obtain ⟨Y, hYp⟩ := Y
  subst hY
  refine ⟨⟨⟨ObjectProperty.homMk (Over.homMk X.obj.hom (by simp))⟩, fun f ↦ ?_⟩⟩
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  have := Over.w f.hom
  simpa using this

/-- The automorphism group of an object of `Cov(B)` is the categorical deck group of its
projection. -/
theorem nonempty_aut_mulEquiv_deckGroup (X : Covering B) :
    Nonempty {φ : Aut X ≃* Covering.DeckGroup X.obj.hom //
      ∀ g : Aut X, (φ g).hom.left = g.hom.hom.left} :=
  ⟨⟨(ObjectProperty.fullyFaithfulι (isConnectedCovering B)).autMulEquivOfFullyFaithful X,
    fun _ ↦ rfl⟩⟩

/-- The helix covering as an object of `Cov(S¹)`. -/
noncomputable abbrev helix : Covering (TopCat.of Circle) :=
  ⟨Over.mk (TopCat.ofHom Circle.exp), Circle.isCoveringMap_exp,
    (inferInstance : ConnectedSpace ℝ)⟩

/-- The `n`-sheeted covering of the circle as an object of `Cov(S¹)`, for `n ≥ 1`. -/
noncomputable abbrev powCovering (n : ℕ) (hn : n ≠ 0) : Covering (TopCat.of Circle) :=
  ⟨Over.mk (TopCat.ofHom ⟨fun z : Circle ↦ z ^ n, continuous_pow n⟩), isCoveringMap_pow hn,
    (inferInstance : ConnectedSpace Circle)⟩

/-- The translation of the line by `2π` is a morphism from the helix covering to itself. -/
theorem exists_hom_helix_add_two_pi :
    ∃ f : helix ⟶ helix, ∀ t : ℝ, f.hom.left t = t + 2 * Real.pi :=
  ⟨ObjectProperty.homMk (Over.homMk
    (TopCat.ofHom ⟨fun t : ℝ ↦ t + 2 * Real.pi, by fun_prop⟩)
    (TopCat.hom_ext (ContinuousMap.ext fun t ↦ Circle.exp_add_two_pi t))), fun _ ↦ rfl⟩

/-- The translation of the line by `1` is continuous but is not a morphism from the helix
covering to itself. -/
theorem not_exists_hom_helix_add_one :
    ¬ ∃ f : helix ⟶ helix, ∀ t : ℝ, f.hom.left t = t + 1 := by
  rintro ⟨f, hf⟩
  have h0 : Circle.exp (f.hom.left (0 : ℝ)) = Circle.exp 0 :=
    ConcreteCategory.congr_hom (Over.w f.hom) (0 : ℝ)
  have h1 : Circle.exp 1 = 1 := by
    have h := hf 0
    rw [zero_add] at h
    rw [← h, h0, Circle.exp_zero]
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
  have hpi := Real.two_le_pi
  rcases lt_trichotomy n 0 with hlt | rfl | hgt
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    nlinarith
  · simp at hn
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
    nlinarith

/-- The helix covering maps to the `n`-sheeted covering of the circle by `t ↦ exp (i t / n)`: the
universal covering maps to every connected covering. -/
theorem exists_hom_helix_powCovering (n : ℕ) (hn : n ≠ 0) :
    ∃ f : helix ⟶ powCovering n hn, ∀ t : ℝ, f.hom.left t = Circle.exp (t / n) := by
  refine ⟨ObjectProperty.homMk (Over.homMk
    (TopCat.ofHom ⟨fun t : ℝ ↦ Circle.exp (t / n), by fun_prop⟩)
    (TopCat.hom_ext (ContinuousMap.ext fun (t : ℝ) ↦ ?_))), fun _ ↦ rfl⟩
  change Circle.exp (t / n) ^ n = Circle.exp t
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ t (Nat.cast_ne_zero.2 hn)]

end Covering

end DeckTransformationsSanity
