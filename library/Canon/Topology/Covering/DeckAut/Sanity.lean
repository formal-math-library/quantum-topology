import Canon.Topology.Covering.DeckAut
import Canon.Topology.Covering.Deck.Sanity
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Tests for the deck transformation group of a connected covering

Tests for `TopCat.Covering.DeckAut`: its elements are the maps of the total space over the base
that have an inverse over the base, with composition as product; it is the group of deck
transformations in both forms of `Canon.Topology.Covering.Deck`; it acts freely on the total
space, and on the total space regarded over any space under the base.  For the `n`-sheeted
covering `z ↦ zⁿ` of the circle the group is cyclic of order `n`, the quotient of the fundamental
group `ℤ` of the circle by the image `n ℤ` of the fundamental group of the total space; for the
helix covering it is infinite cyclic, and for the identity covering it is trivial.
-/

namespace DeckAutSanity

open CategoryTheory TopCat DeckTransformationsSanity

universe u

attribute [local instance] Circle.locallyPathConnectedSpace

section General

variable {T : TopCat.{u}}

/-- A deck transformation `g` commutes with the covering `f`: `f (g x) = f x`. -/
theorem proj_apply (P : (isConnectedCovering T).FullSubcategory) (g : Covering.DeckAut P)
    (x : P.obj.left) : P.obj.hom (g.hom.hom.left x) = P.obj.hom x :=
  ConcreteCategory.congr_hom (Over.w g.hom.hom) x

/-- The product of the deck group is composition of maps, and its unit is the identity map. -/
theorem mul_apply (P : (isConnectedCovering T).FullSubcategory) (g g' : Covering.DeckAut P)
    (x : P.obj.left) :
    (g * g').hom.hom.left x = g.hom.hom.left (g'.hom.hom.left x) ∧
      (1 : Covering.DeckAut P).hom.hom.left x = x :=
  ⟨rfl, rfl⟩

/-- The inverse of a deck transformation in the deck group is its inverse as a map. -/
theorem inv_apply (P : (isConnectedCovering T).FullSubcategory) (g : Covering.DeckAut P)
    (x : P.obj.left) :
    (g⁻¹).hom.hom.left (g.hom.hom.left x) = x ∧ g.hom.hom.left ((g⁻¹).hom.hom.left x) = x :=
  ⟨congrArg (fun k : Covering.DeckAut P => k.hom.hom.left x) (inv_mul_cancel g),
    congrArg (fun k : Covering.DeckAut P => k.hom.hom.left x) (mul_inv_cancel g)⟩

/-- The form of the source: a continuous map `g` of the total space with `f ∘ g = f` that has an
inverse `h` with `f ∘ h = f` is the underlying map of exactly one element of the deck group. -/
theorem existsUnique_of_inverse (P : (isConnectedCovering T).FullSubcategory)
    (g h : P.obj.left ⟶ P.obj.left)
    (hg : g ≫ P.obj.hom = P.obj.hom) (hh : h ≫ P.obj.hom = P.obj.hom)
    (hgh : g ≫ h = 𝟙 P.obj.left) (hhg : h ≫ g = 𝟙 P.obj.left) :
    ∃! k : Covering.DeckAut P, k.hom.hom.left = g := by
  refine ⟨⟨ObjectProperty.homMk (Over.homMk g hg), ObjectProperty.homMk (Over.homMk h hh),
    ?_, ?_⟩, rfl, fun k hk => ?_⟩
  · apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact hgh
  · apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact hhg
  · apply Aut.ext
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact hk

/-- The group is the deck group of the covering in its categorical form: the automorphisms of
the projection among the spaces over the base. -/
theorem nonempty_mulEquiv_deckGroup (P : (isConnectedCovering T).FullSubcategory) :
    Nonempty {φ : Covering.DeckAut P ≃* Covering.DeckGroup P.obj.hom //
      ∀ g : Covering.DeckAut P, (φ g).hom.left = g.hom.hom.left} :=
  ⟨⟨(ObjectProperty.fullyFaithfulι (isConnectedCovering T)).autMulEquivOfFullyFaithful P,
    fun _ ↦ rfl⟩⟩

/-- The group is the group of deck transformations of the covering as a group of homeomorphisms
of the total space: an element goes to its underlying map. -/
theorem nonempty_mulEquiv_deckTransformations (P : (isConnectedCovering T).FullSubcategory) :
    Nonempty {φ : Covering.DeckAut P ≃*
        deckTransformations (P.obj.hom.hom : P.obj.left → T) //
      ∀ (g : Covering.DeckAut P) (x : P.obj.left),
        (φ g : P.obj.left ≃ₜ P.obj.left) x = g.hom.hom.left x} := by
  obtain ⟨φ, hφ⟩ := nonempty_mulEquiv_deckGroup P
  obtain ⟨ψ, hψ⟩ := nonempty_deckGroup_mulEquiv P.obj.hom
  refine ⟨⟨φ.trans ψ, fun g x => ?_⟩⟩
  rw [MulEquiv.trans_apply, hψ, hφ]

/-- For a connected and locally path connected base, as a cell complex of the homotopy type of
a classifying space is, the coverings in question are the objects of the category `Cov(T)` of
`TopCat.Covering`, and the group is the automorphism group of the covering there. -/
theorem deckAut_eq_aut_covering [ConnectedSpace T] [LocallyPathConnectedSpace T]
    (P : Covering T) : Covering.DeckAut P = Aut P :=
  rfl

/-- Two deck transformations of a connected covering that agree at one point are equal. -/
theorem eq_of_apply_eq (P : (isConnectedCovering T).FullSubcategory) (g g' : Covering.DeckAut P)
    (x : P.obj.left) (h : g.hom.hom.left x = g'.hom.hom.left x) : g = g' := by
  have hX : ConnectedSpace P.obj.left := P.property.2
  have hfg : (P.obj.hom : P.obj.left → T) ∘ g.hom.hom.left = P.obj.hom ∘ g'.hom.hom.left := by
    ext e
    exact (ConcreteCategory.congr_hom (Over.w g.hom.hom) e).trans
      (ConcreteCategory.congr_hom (Over.w g'.hom.hom) e).symm
  have key := P.property.1.eq_of_comp_eq g.hom.hom.left.hom.continuous
    g'.hom.hom.left.hom.continuous hfg x h
  apply Aut.ext
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  ext e
  exact congrFun key e

/-- The deck group of a connected covering acts freely on the total space: a deck
transformation that fixes a point is the identity. -/
theorem eq_one_of_apply_eq (P : (isConnectedCovering T).FullSubcategory) (g : Covering.DeckAut P)
    (x : P.obj.left) (h : g.hom.hom.left x = x) : g = 1 :=
  eq_of_apply_eq P g 1 x h

/-- The deck group acts on the total space regarded over any space under the base: for a
continuous map `η : T → X`, a deck transformation of `f` is a deck transformation of `η ∘ f`,
and this is an injective homomorphism of groups. -/
theorem exists_injective_hom_deckGroup_comp (P : (isConnectedCovering T).FullSubcategory)
    {X : TopCat.{u}} (η : T ⟶ X) :
    ∃ φ : Covering.DeckAut P →* Covering.DeckGroup (P.obj.hom ≫ η),
      Function.Injective φ ∧ ∀ g : Covering.DeckAut P, (φ g).hom.left = g.hom.hom.left := by
  refine ⟨((ObjectProperty.ι (isConnectedCovering T) ⋙ Over.map η).mapAut P : _), ?_,
    fun _ => rfl⟩
  intro g g' h
  apply Aut.ext
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact congrArg (fun k : Covering.DeckGroup (P.obj.hom ≫ η) => k.hom.left) h

/-- The identity covering has trivial deck group. -/
theorem subsingleton_deckAut_id (P : (isConnectedCovering T).FullSubcategory)
    (hP : P.obj = Over.mk (𝟙 T)) : Subsingleton (Covering.DeckAut P) := by
  obtain ⟨φ, -⟩ := nonempty_mulEquiv_deckGroup P
  obtain ⟨Q, hQ⟩ := P
  subst hP
  exact @Equiv.subsingleton _ _ φ.toEquiv (subsingleton_deckGroup_id T)

end General

section Examples

/-- The identity covering of the real line has trivial deck group. -/
theorem subsingleton_deckAut_id_real (P : (isConnectedCovering (TopCat.of ℝ)).FullSubcategory)
    (hP : P.obj = Over.mk (𝟙 (TopCat.of ℝ))) : Subsingleton (Covering.DeckAut P) :=
  subsingleton_deckAut_id P hP

/-- The `n`-sheeted covering `z ↦ zⁿ` of the circle has exactly `n` deck transformations. -/
theorem natCard_deckAut_pow (n : ℕ) (hn : n ≠ 0)
    (P : (isConnectedCovering (TopCat.of Circle)).FullSubcategory)
    (hP : P.obj = Over.mk (TopCat.ofHom ⟨fun z : Circle ↦ z ^ n, continuous_pow n⟩)) :
    Nat.card (Covering.DeckAut P) = n := by
  obtain ⟨φ, -⟩ := nonempty_mulEquiv_deckTransformations P
  obtain ⟨Q, hQ⟩ := P
  subst hP
  rw [Nat.card_congr φ.toEquiv]
  exact natCard_deckTransformations_pow hn

/-- The deck group of the `n`-sheeted covering `z ↦ zⁿ` of the circle is cyclic. -/
theorem isCyclic_deckAut_pow (n : ℕ) (hn : n ≠ 0)
    (P : (isConnectedCovering (TopCat.of Circle)).FullSubcategory)
    (hP : P.obj = Over.mk (TopCat.ofHom ⟨fun z : Circle ↦ z ^ n, continuous_pow n⟩)) :
    IsCyclic (Covering.DeckAut P) := by
  have hcard := natCard_deckAut_pow n hn P hP
  have : Finite (Covering.DeckAut P) := Nat.finite_of_card_ne_zero (hcard.trans_ne hn)
  obtain ⟨φ, -⟩ := nonempty_mulEquiv_deckTransformations P
  obtain ⟨Q, hQ⟩ := P
  subst hP
  have hrot (f : deckTransformations (fun z : Circle ↦ z ^ n)) (z : Circle) :
      (f : Circle ≃ₜ Circle) z = (f : Circle ≃ₜ Circle) 1 * z := by
    obtain ⟨ζ, -, hf⟩ := (mem_deckTransformations_pow_iff hn).1 f.2
    rw [hf]
    simp
  let ψ : deckTransformations (fun z : Circle ↦ z ^ n) →* ℂ :=
    { toFun := fun f => (((f : Circle ≃ₜ Circle) 1 : Circle) : ℂ)
      map_one' := rfl
      map_mul' := fun f g => by
        change ((((f : Circle ≃ₜ Circle) ((g : Circle ≃ₜ Circle) 1)) : Circle) : ℂ) = _
        rw [hrot f, Circle.coe_mul] }
  refine isCyclic_of_injective_ringHom (ψ.comp φ.toMonoidHom) (fun g g' h => ?_)
  refine φ.injective (Subtype.ext ?_)
  exact DeckTransformationsSanity.eq_of_apply_eq (isCoveringMap_pow hn) (φ g).2 (φ g').2 1
    (Circle.ext h)

/-- The deck group of the `n`-sheeted covering `z ↦ zⁿ` of the circle is the cyclic group
`ℤ / n`: the quotient of the fundamental group `ℤ` of the circle by the image `n ℤ` of the
fundamental group of the total space, as the source says of coverings of classifying spaces. -/
theorem nonempty_zmod_mulEquiv_deckAut_pow (n : ℕ) (hn : n ≠ 0)
    (P : (isConnectedCovering (TopCat.of Circle)).FullSubcategory)
    (hP : P.obj = Over.mk (TopCat.ofHom ⟨fun z : Circle ↦ z ^ n, continuous_pow n⟩)) :
    Nonempty (Multiplicative (ZMod n) ≃* Covering.DeckAut P) := by
  have hcard := natCard_deckAut_pow n hn P hP
  have hcyc := isCyclic_deckAut_pow n hn P hP
  exact ⟨hcard ▸ zmodCyclicMulEquiv hcyc⟩

/-- The deck group of the `n`-sheeted covering of the circle is abelian. -/
theorem mul_comm_deckAut_pow (n : ℕ) (hn : n ≠ 0)
    (P : (isConnectedCovering (TopCat.of Circle)).FullSubcategory)
    (hP : P.obj = Over.mk (TopCat.ofHom ⟨fun z : Circle ↦ z ^ n, continuous_pow n⟩))
    (g g' : Covering.DeckAut P) : g * g' = g' * g := by
  have := isCyclic_deckAut_pow n hn P hP
  let _ := IsCyclic.commGroup (α := Covering.DeckAut P)
  exact mul_comm g g'

/-- The deck transformations of `z ↦ zⁿ` are the rotations by the `n`-th roots of unity: such a
rotation is a deck transformation. -/
theorem exists_deckAut_pow_rotation (n : ℕ) (hn : n ≠ 0) (ζ : Circle) (hζ : ζ ^ n = 1) :
    ∃ g : Covering.DeckAut (powCovering n hn),
      ∀ z : Circle, g.hom.hom.left z = (Homeomorph.mulLeft ζ : Circle ≃ₜ Circle) z := by
  obtain ⟨φ, hφ⟩ := nonempty_mulEquiv_deckTransformations (powCovering n hn)
  refine ⟨φ.symm ⟨(Homeomorph.mulLeft ζ : Circle ≃ₜ Circle),
    (mulLeft_mem_deckTransformations_pow_iff n ζ).2 hζ⟩, fun z => ?_⟩
  rw [← hφ, MulEquiv.apply_symm_apply]

/-- A rotation of the circle by a number that is not an `n`-th root of unity is not a deck
transformation of `z ↦ zⁿ`. -/
theorem not_exists_deckAut_pow_rotation (n : ℕ) (hn : n ≠ 0) (ζ : Circle) (hζ : ζ ^ n ≠ 1) :
    ¬ ∃ g : Covering.DeckAut (powCovering n hn),
      ∀ z : Circle, g.hom.hom.left z = (Homeomorph.mulLeft ζ : Circle ≃ₜ Circle) z := by
  rintro ⟨g, hg⟩
  have h : (fun w : Circle => w ^ n) (g.hom.hom.left (1 : Circle)) = (1 : Circle) ^ n :=
    proj_apply (powCovering n hn) g (1 : Circle)
  rw [hg 1] at h
  have h' : (ζ * 1) ^ n = (1 : Circle) ^ n := h
  rw [mul_one, one_pow] at h'
  exact hζ h'

/-- The helix covering `ℝ → S¹` of the circle has an infinite cyclic deck group: the quotient
of the fundamental group `ℤ` of the circle by the trivial fundamental group of the line. -/
theorem nonempty_int_mulEquiv_deckAut_exp
    (P : (isConnectedCovering (TopCat.of Circle)).FullSubcategory)
    (hP : P.obj = Over.mk (TopCat.ofHom Circle.exp)) :
    Nonempty (Multiplicative ℤ ≃* Covering.DeckAut P) := by
  obtain ⟨φ, -⟩ := nonempty_mulEquiv_deckGroup P
  obtain ⟨Q, hQ⟩ := P
  subst hP
  obtain ⟨ψ⟩ := nonempty_int_mulEquiv_deckGroup_exp
  exact ⟨ψ.trans φ.symm⟩

/-- The translation of the line by `1` is a homeomorphism of the total space of the helix
covering that is not a deck transformation. -/
theorem not_exists_deckAut_helix_add_one :
    ¬ ∃ g : Covering.DeckAut helix, ∀ t : ℝ, g.hom.hom.left t = t + 1 := by
  rintro ⟨g, hg⟩
  exact not_exists_hom_helix_add_one ⟨g.hom, hg⟩

end Examples

end DeckAutSanity
