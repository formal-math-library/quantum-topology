/-
Tests for the graded vector spaces supported on a set of degrees.
-/
import Canon.Published.VecG.SupportedOn
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for the graded vector spaces supported on a set of degrees

* Values: `δ_g` is supported on `S` exactly when `g` is in `S`; the whole group supports every
  object, the empty set only the zero objects; an object is supported on `S` exactly when its
  homogeneous components `Hom(δ_g, X)` vanish for `g` outside `S`.
* Properties: the supports of a tensor product, a dual, a subobject and a quotient.
* The statement of the source: over a field, `H ↦ supportedOn H` is a bijection from the
  subgroups of `G` to the tensor subcategories of `Vec_G^ω`, and the tensor subcategory of `H` is
  `Vec_H` with the restricted cocycle.
* Example: the permutations of three letters, with the subgroup that fixes one of them.
-/

namespace Published.VecG.SupportedOnSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.VecG
open scoped Pointwise

universe u v v'

section Ring

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The one-dimensional object of degree `g` is supported on `S` exactly when `g` is in `S`. -/
theorem supportedOn_single_iff (S : Set G) (g : G) :
    supportedOn S (single k ω g) ↔ g ∈ S :=
  ⟨fun h => h PUnit.unit, fun h _ => h⟩

/-- Every object is supported on the whole group. -/
theorem supportedOn_univ : (supportedOn Set.univ : ObjectProperty (VecG k ω)) = ⊤ :=
  funext fun _ => eq_true fun _ => Set.mem_univ _

/-- An object is supported on `S` exactly when its homogeneous component of degree `g`, the
space of the morphisms from `δ_g`, vanishes for every `g` outside `S`. -/
theorem supportedOn_iff_hom_single_eq_zero [Nontrivial k] (S : Set G) (X : VecG k ω) :
    supportedOn S X ↔ ∀ g ∉ S, ∀ f : single k ω g ⟶ X, f = 0 := by
  constructor
  · intro h g hg f
    exact hom_ext fun u j => mat_eq_zero f fun hgj => hg (by
      change g = X.deg j at hgj
      exact hgj ▸ h j)
  · intro h i
    by_contra hi
    have h1 := congrArg (fun f => mat f PUnit.unit i) (h _ hi (incl X i))
    simp [mat_incl] at h1

/-- An object is supported on `S` exactly when every morphism to `δ_g` vanishes for every `g`
outside `S`. -/
theorem supportedOn_iff_to_single_eq_zero [Nontrivial k] (S : Set G) (X : VecG k ω) :
    supportedOn S X ↔ ∀ g ∉ S, ∀ f : X ⟶ single k ω g, f = 0 := by
  constructor
  · intro h g hg f
    exact hom_ext fun i u => mat_eq_zero f fun hgi => hg (by
      change X.deg i = g at hgi
      exact hgi ▸ h i)
  · intro h i
    by_contra hi
    have h1 := congrArg (fun f => mat f i PUnit.unit) (h _ hi (proj X i))
    simp [mat_proj] at h1

/-- Only the zero objects are supported on the empty set. -/
theorem supportedOn_empty_iff [Nontrivial k] (X : VecG k ω) :
    supportedOn ∅ X ↔ IsZero X := by
  constructor
  · intro h
    have : IsEmpty X.ι := ⟨fun i => h i⟩
    exact (IsZero.iff_id_eq_zero X).2 (hom_ext fun i => isEmptyElim i)
  · intro h
    rw [supportedOn_iff_hom_single_eq_zero]
    exact fun g _ f => h.eq_of_tgt f 0

/-- A subobject of an object supported on `S` is supported on `S`. -/
theorem supportedOn_of_mono [Nontrivial k] {S : Set G} {X A : VecG k ω} (m : A ⟶ X) [Mono m]
    (hX : supportedOn S X) : supportedOn S A := by
  rw [supportedOn_iff_hom_single_eq_zero] at hX ⊢
  intro g hg f
  rw [← cancel_mono m, hX g hg (f ≫ m), zero_comp]

/-- A quotient of an object supported on `S` is supported on `S`. -/
theorem supportedOn_of_epi [Nontrivial k] {S : Set G} {X B : VecG k ω} (p : X ⟶ B) [Epi p]
    (hX : supportedOn S X) : supportedOn S B := by
  rw [supportedOn_iff_to_single_eq_zero] at hX ⊢
  intro g hg f
  rw [← cancel_epi p, hX g hg (p ≫ f), comp_zero]

/-- The tensor product of objects supported on `S` and on `T` is supported on the products of
elements of `S` and of `T`. -/
theorem supportedOn_tensor {S T : Set G} {X Y : VecG k ω} (hX : supportedOn S X)
    (hY : supportedOn T Y) : supportedOn (S * T) (X ⊗ Y) :=
  fun p => Set.mul_mem_mul (hX p.1) (hY p.2)

/-- A right dual of an object supported on `S` is supported on the inverses of `S`. -/
theorem supportedOn_right_dual [Nontrivial k] {S : Set G} {X Y : VecG k ω} [ExactPairing X Y]
    (hX : supportedOn S X) : supportedOn S⁻¹ Y := by
  rw [supportedOn_iff_hom_single_eq_zero]
  intro g hg f
  have h1 : ∀ f : single k ω g ⊗ X ⟶ 𝟙_ (VecG k ω), f = 0 := fun f =>
    hom_ext fun p u => mat_eq_zero f fun h => hg (by
      change g * X.deg p.2 = 1 at h
      rw [Set.mem_inv, inv_eq_of_mul_eq_one_right h]
      exact hX p.2)
  have h2 : Subsingleton (single k ω g ⊗ X ⟶ 𝟙_ (VecG k ω)) :=
    ⟨fun f f' => (h1 f).trans (h1 f').symm⟩
  have h3 := (tensorRightHomEquiv (single k ω g) X Y (𝟙_ (VecG k ω))).symm.subsingleton
  have h4 : f ≫ (λ_ Y).inv = 0 := Subsingleton.elim _ _
  rw [← cancel_mono (λ_ Y).inv, h4, zero_comp]

/-- The class of a subgroup contains the unit object and is closed under tensor products. -/
theorem isMonoidal_supportedOn (H : Subgroup G) :
    ObjectProperty.IsMonoidal (supportedOn (k := k) (ω := ω) (H : Set G)) where
  prop_unit := fun _ => H.one_mem
  prop_tensor _ _ hX hY := fun p => H.mul_mem (hX p.1) (hY p.2)

/-- For a subset that is not closed under products the class is not closed under tensor
products. -/
theorem exists_not_supportedOn_tensor {S : Set G} {g h : G} (hg : g ∈ S) (hh : h ∈ S)
    (hgh : g * h ∉ S) : ∃ X Y : VecG k ω, supportedOn S X ∧ supportedOn S Y ∧
      ¬ supportedOn S (X ⊗ Y) :=
  ⟨single k ω g, single k ω h, fun _ => hg, fun _ => hh,
    fun hS => hgh (hS (PUnit.unit, PUnit.unit))⟩

/-- The objects supported on a subgroup `H` are the graded vector spaces of `H`, with the
restricted cocycle: relabelling degrees along the inclusion of `H` is a fully faithful monoidal
functor with this essential image. -/
theorem essImage_pushforward_eq_supportedOn [Nontrivial k] (H : Subgroup G)
    (ωH : groupCohomology.mulCocycles₃ H kˣ) (φ : CocycleHom ωH ω)
    (hφ : φ.toMonoidHom = H.subtype) :
    (pushforward φ).Full ∧ (pushforward φ).Faithful ∧ Nonempty (pushforward φ).Monoidal ∧
      (pushforward φ).essImage = supportedOn (H : Set G) := by
  refine ⟨pushforward_full φ (by rw [hφ]; exact H.subtype_injective), inferInstance,
    ⟨inferInstance⟩, funext fun X => propext ?_⟩
  rw [essImage_pushforward_iff, hφ]
  simp [supportedOn]

end Ring

section Field

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- A tensor subcategory of `Vec_G^ω`, as a class of objects: it is closed under finite direct
sums, subobjects, quotients, tensor products and duals, and contains the unit object. -/
structure IsTensorSubcategory (P : ObjectProperty (VecG k ω)) : Prop where
  biproduct : ∀ {n : ℕ} {Y : Fin n → VecG k ω} (b : Bicone Y), b.IsBilimit →
    (∀ i, P (Y i)) → P b.pt
  sub : ∀ {X A : VecG k ω} (m : A ⟶ X) [Mono m], P X → P A
  quotient : ∀ {X B : VecG k ω} (p : X ⟶ B) [Epi p], P X → P B
  unit : P (𝟙_ (VecG k ω))
  tensor : ∀ {X Y : VecG k ω}, P X → P Y → P (X ⊗ Y)
  dual : ∀ {X Y : VecG k ω} [ExactPairing X Y], P X → P Y

/-- The objects supported on a subgroup form a tensor subcategory. -/
theorem isTensorSubcategory_supportedOn (H : Subgroup G) :
    IsTensorSubcategory (supportedOn (H : Set G) : ObjectProperty (VecG k ω)) where
  biproduct {n Y} b hb hY := by
    rw [supportedOn_iff_hom_single_eq_zero]
    intro g hg f
    rw [← Category.comp_id f, ← IsBilimit.total hb, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Category.assoc, (supportedOn_iff_hom_single_eq_zero _ _).1 (hY i) g hg (f ≫ b.π i),
      zero_comp]
  sub m _ hX := supportedOn_of_mono m hX
  quotient p _ hX := supportedOn_of_epi p hX
  unit := fun _ => H.one_mem
  tensor hX hY := fun p => H.mul_mem (hX p.1) (hY p.2)
  dual {X Y} _ hX := fun i => by
    have h := supportedOn_right_dual hX i
    exact inv_mem_iff.1 h

/-- The tensor subcategories of `Vec_G^ω` are in bijection with the subgroups of `G`: each
consists of the objects supported on exactly one subgroup. -/
theorem existsUnique_subgroup_eq_supportedOn {P : ObjectProperty (VecG k ω)}
    (hP : IsTensorSubcategory P) : ∃! H : Subgroup G, P = supportedOn (H : Set G) := by
  have hiso : ∀ {X Y : VecG k ω}, (X ≅ Y) → P X → P Y := fun e hX => hP.sub e.inv hX
  let H : Subgroup G :=
    { carrier := {g | P (single k ω g)}
      one_mem' := hP.unit
      mul_mem' := fun {a b} ha hb =>
        hiso (X := single k ω a ⊗ single k ω b)
          (monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) fun _ => 1) (hP.tensor ha hb)
      inv_mem' := fun {a} ha => hP.dual (X := single k ω a) (Y := (single k ω a)ᘁ) ha }
  have hH : P = supportedOn (H : Set G) := by
    funext X
    refine propext ⟨fun hX i => ?_, fun hX => ?_⟩
    · have : Mono (incl X i) := mono_of_mono_fac (incl_proj X i)
      exact hP.sub (incl X i) hX
    · obtain ⟨n, e⟩ : ∃ n, Nonempty (Fin n ≃ X.ι) := ⟨_, ⟨(Fintype.equivFin X.ι).symm⟩⟩
      exact hP.biproduct ((decompBicone X).whisker e.some)
        ((Bicone.whiskerIsBilimitIff (decompBicone X) e.some).2 (decompIsBilimit X))
        fun i => hX (e.some i)
  refine ⟨H, hH, fun H' hH' => ?_⟩
  ext g
  rw [← SetLike.mem_coe, ← supportedOn_single_iff (k := k) (ω := ω), ← hH', hH,
    supportedOn_single_iff, SetLike.mem_coe]

/-- In the group of the permutations of three letters, the sum of the lines of degrees `1` and
`(0 1)` is supported on the subgroup that fixes the letter `2`, and the line of degree `(1 2)` is
not. -/
theorem supportedOn_stabilizer_perm
    (ω : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ) :
    supportedOn (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) : Set _)
        (Obj.of k ω Bool fun b => if b then 1 else Equiv.swap 0 1) ∧
      ¬ supportedOn (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) : Set _)
        (single k ω (Equiv.swap 1 2)) := by
  constructor
  · have h : ∀ b : Bool, (if b then 1 else Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 2 := by decide
    exact h
  · rw [supportedOn_single_iff]
    simp [MulAction.mem_stabilizer_iff]

end Field

end Published.VecG.SupportedOnSanity
