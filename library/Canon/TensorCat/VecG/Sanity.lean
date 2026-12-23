import Canon.TensorCat.VecG
import Canon.Lemmas.GroupCohomology.CocycleExamples
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Equivalence
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Tests for finite graded sets and for the category `Vec_G^ω`

Finite graded sets: the one-point sets, as many as there are degrees, a finite group graded by
itself, extensionality, the gradings of a finite type counted by its maps to the group, and an
infinite type is not the underlying type of one.

The category `Vec_G^ω`, for every commutative ring `k`, group `G` and 3-cocycle `ω`:

* the objects `δ_g`: `δ_g ⊗ δ_h ≅ δ_{gh}`, the unit is `δ_1`, every `δ_g` is invertible,
  `Hom(δ_g, δ_h) = 0` for `g ≠ h`, `End(δ_g) = k`, and `δ_g ≅ δ_h` only for `g = h`; for
  non-commuting `g` and `h` the objects `δ_g ⊗ δ_h` and `δ_h ⊗ δ_g` are not isomorphic;
* the associator and the unitors on the objects `δ_g` are the scalars `ω g h m`,
  `(ω 1 1 g)⁻¹` and `ω g 1 1`, the triangle identity on `δ_g` and `δ_h` reads
  `ω g 1 h = ω g 1 1 * ω 1 1 h`, and the unitors carry no scalars exactly when the cocycle is
  normalized;
* every object is the direct sum of the objects `δ_g` spanned by its basis vectors, and the
  object with the empty basis is a zero object;
* the morphisms `X ⟶ Y` are exactly the linear maps between the free modules on the bases
  that preserve the grading, with composition of morphisms the composition of maps, and
  over a field every finite-dimensional graded vector space is the free graded module on
  the basis of an object;
* every finitely supported family of natural numbers is the family of graded dimensions of
  an object, the graded dimensions of a tensor product are given by convolution, and over a
  nonzero ring two objects are isomorphic exactly when their graded dimensions agree;
* cocycles that differ by the coboundary of a 2-cochain give categories that are equivalent
  as `k`-linear monoidal categories, by a functor that fixes every `δ_g`;
* for the trivial group every matrix is a morphism.

The last section computes the associator and the unitors for an explicit cocycle on the
group with two elements that is neither normalized nor equal to its inverse, and for a
normalized cocycle on that group that is not cohomologous to the trivial one, for which the
associator of `(δ_a ⊗ δ_a) ⊗ δ_a` is `-1`; it also gives two non-commuting permutations whose
objects do not commute under the tensor product.
-/

namespace TensorCat

namespace VecGSanity

universe u v

open CategoryTheory MonoidalCategory VecG

/-! ### Finite graded sets -/

section GradedSets

variable {G : Type v}

/-- The graded set with one element, of degree `g`. -/
def point (g : G) : FinGradedSet G := ⟨PUnit, fun _ => g⟩

/-- A finite group, or any finite type, graded by itself: the degree is the identity. -/
def regular (G : Type) [Fintype G] [DecidableEq G] : FinGradedSet G := ⟨G, id⟩

/-- The one-point graded sets of different degrees are different. -/
theorem point_injective : Function.Injective (point : G → FinGradedSet G) := by
  intro g h hgh
  have h1 : (point g).deg PUnit.unit = g := rfl
  have h2 : ∀ (S T : FinGradedSet G) (e : S = T) (i : S.ι),
      S.deg i = T.deg (cast (by rw [e]) i) := by
    rintro S T rfl i
    rfl
  have h3 := h2 _ _ hgh PUnit.unit
  exact h3

/-- A finite graded set is determined by its underlying type and its degree map. -/
theorem finGradedSet_ext (S T : FinGradedSet G) (h : S.ι = T.ι)
    (hd : ∀ i, S.deg i = T.deg (cast h i)) : S = T := by
  obtain ⟨ι, d⟩ := S
  obtain ⟨ι', d'⟩ := T
  dsimp only at h hd
  subst h
  have hdd : d = d' := funext hd
  subst hdd
  congr 1
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

/-- The gradings of a point are counted by `G`: there are as many finite graded sets with
underlying type `PUnit` as there are elements of `G`, the degree of the point being the only
datum. -/
theorem card_gradings_punit : Nat.card {S : FinGradedSet G // S.ι = PUnit} = Nat.card G := by
  refine Nat.card_congr ⟨fun S => S.1.deg (cast S.2.symm PUnit.unit), fun g => ⟨point g, rfl⟩,
    ?_, fun g => rfl⟩
  rintro ⟨⟨ι, d⟩, hS⟩
  dsimp only at hS
  subst hS
  exact Subtype.ext (finGradedSet_ext _ _ rfl fun i => rfl)

/-- The gradings of a finite type are counted by its maps to `G`: the degrees of the elements
are arbitrary, and there are no other data. A point has as many gradings as `G` has elements,
and the type without elements has exactly one, the basis of the zero space. -/
theorem card_gradings (ι : Type) [Finite ι] :
    Nat.card {S : FinGradedSet G // S.ι = ι} = Nat.card (ι → G) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine Nat.card_congr ⟨fun S i => S.1.deg (cast S.2.symm i), fun d => ⟨⟨ι, d⟩, rfl⟩, ?_,
    fun d => rfl⟩
  rintro ⟨⟨κ, d⟩, hS⟩
  dsimp only at hS
  subst hS
  exact Subtype.ext (finGradedSet_ext _ _ rfl fun i => rfl)

/-- The underlying type of a finite graded set is finite. -/
theorem finite_ι (S : FinGradedSet G) : Finite S.ι :=
  Finite.of_fintype S.ι

/-- An infinite type is not the underlying type of a finite graded set. -/
theorem ι_ne_nat (S : FinGradedSet G) : S.ι ≠ ℕ := by
  intro h
  have hfin : Finite S.ι := finite_ι S
  rw [h] at hfin
  exact not_finite ℕ

/-- The group graded by itself has as many elements as the group. -/
theorem card_regular (G : Type) [Fintype G] [DecidableEq G] :
    Fintype.card (regular G).ι = Fintype.card G := rfl

/-- The group graded by itself has exactly one element in each degree. -/
theorem card_fibre_regular (G : Type) [Fintype G] [DecidableEq G] (g : G) :
    Fintype.card {i : (regular G).ι // (regular G).deg i = g} = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨g, rfl⟩, fun y => Subtype.ext y.2⟩

end GradedSets

/-! ### The objects `δ_g` -/

section Singles

variable (k : Type u) [CommRing k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The isomorphism `δ_g ⊗ δ_h ≅ δ_{gh}` that sends the basis vector to the basis vector. -/
def singleTensorIso (g h : G) : single k ω g ⊗ single k ω h ≅ single k ω (g * h) :=
  monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1)

/-- `δ_g ⊗ δ_h ≅ δ_{gh}`. -/
theorem single_tensor_single (g h : G) :
    Nonempty (single k ω g ⊗ single k ω h ≅ single k ω (g * h)) :=
  ⟨singleTensorIso k ω g h⟩

/-- The unit object is `δ_1`. -/
theorem unit_eq_single : 𝟙_ (VecG k ω) = single k ω 1 := rfl

/-- Every `δ_g` is invertible, with inverse `δ_{g⁻¹}`: both tensor products are isomorphic
to the unit object. -/
theorem single_tensor_single_inv (g : G) :
    Nonempty (single k ω g ⊗ single k ω g⁻¹ ≅ 𝟙_ (VecG k ω)) ∧
      Nonempty (single k ω g⁻¹ ⊗ single k ω g ≅ 𝟙_ (VecG k ω)) :=
  ⟨⟨singleTensorIso k ω g g⁻¹ ≪≫ eqToIso (congrArg (single k ω) (mul_inv_cancel g))⟩,
    ⟨singleTensorIso k ω g⁻¹ g ≪≫ eqToIso (congrArg (single k ω) (inv_mul_cancel g))⟩⟩

/-- There is no nonzero morphism `δ_g ⟶ δ_h` for `g ≠ h`. -/
theorem hom_single_eq_zero {g h : G} (hgh : g ≠ h) (f : single k ω g ⟶ single k ω h) :
    f = 0 := by
  apply hom_ext
  intro i j
  exact mat_eq_zero f hgh

/-- Every endomorphism of `δ_g` is a scalar multiple of the identity. -/
theorem end_single (g : G) (f : single k ω g ⟶ single k ω g) :
    f = mat f PUnit.unit PUnit.unit • 𝟙 (single k ω g) := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [mat_smul, mat_id]
  simp

/-- `End(δ_g) = k`: the scalar multiples of the identity of `δ_g` are in bijection with
`k`. -/
theorem smul_id_single_bijective (g : G) :
    Function.Bijective fun c : k => c • 𝟙 (single k ω g) := by
  constructor
  · intro c c' h
    have h' := congrArg (fun f => mat f PUnit.unit PUnit.unit) h
    change (c • mat (𝟙 (single k ω g))) PUnit.unit PUnit.unit =
      (c' • mat (𝟙 (single k ω g))) PUnit.unit PUnit.unit at h'
    rw [mat_id] at h'
    simpa using h'
  · intro f
    exact ⟨mat f PUnit.unit PUnit.unit, (end_single k ω g f).symm⟩

/-- Over a nonzero ring the identity of `δ_g` is not zero. -/
theorem id_single_ne_zero [Nontrivial k] (g : G) : 𝟙 (single k ω g) ≠ 0 := by
  intro h
  have h' := congrArg (fun f => mat f PUnit.unit PUnit.unit) h
  rw [mat_id, mat_zero] at h'
  simp at h'

/-- Over a nonzero ring the objects `δ_g` are pairwise non-isomorphic. -/
theorem single_iso_iff [Nontrivial k] (g h : G) :
    Nonempty (single k ω g ≅ single k ω h) ↔ g = h := by
  constructor
  · rintro ⟨e⟩
    by_contra hgh
    apply id_single_ne_zero k ω g
    rw [← e.hom_inv_id, hom_single_eq_zero k ω hgh e.hom, Limits.zero_comp]
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- The tensor product of `Vec_G^ω` is not commutative when the group is not: for
non-commuting `g` and `h` the objects `δ_g ⊗ δ_h` and `δ_h ⊗ δ_g` are not isomorphic. -/
theorem not_iso_tensor_swap [Nontrivial k] {g h : G} (hgh : g * h ≠ h * g) :
    IsEmpty (single k ω g ⊗ single k ω h ≅ single k ω h ⊗ single k ω g) := by
  constructor
  intro e
  apply hgh
  rw [← single_iso_iff k ω]
  exact ⟨(singleTensorIso k ω g h).symm ≪≫ e ≪≫ singleTensorIso k ω h g⟩

/-- Scalars multiply under the tensor product: `(a • 𝟙) ⊗ (b • 𝟙) = (a * b) • 𝟙`. -/
theorem smul_tensor_smul (X Y : VecG k ω) (a b : k) :
    (a • 𝟙 X) ⊗ₘ (b • 𝟙 Y) = (a * b) • 𝟙 (X ⊗ Y) := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨i', j'⟩
  rw [mat_tensorHom, mat_smul, mat_smul, mat_smul, mat_id, mat_id, mat_id]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> simp [h1, h2]

end Singles

/-! ### The associator and the unitors on the objects `δ_g` -/

section Structure

variable (k : Type u) [CommRing k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The associator `(δ_g ⊗ δ_h) ⊗ δ_m ≅ δ_g ⊗ (δ_h ⊗ δ_m)` is the scalar `ω g h m`. -/
theorem associator_single (g h m : G) :
    mat (α_ (single k ω g) (single k ω h) (single k ω m)).hom
      ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit) =
      (ω.1 g h m : k) := by
  rw [mat_associator_hom]
  rfl

/-- The left unitor `𝟙 ⊗ δ_g ≅ δ_g` is the scalar `(ω 1 1 g)⁻¹`. -/
theorem leftUnitor_single (g : G) :
    mat (λ_ (single k ω g)).hom (PUnit.unit, PUnit.unit) PUnit.unit =
      (((ω.1 1 1 g)⁻¹ : kˣ) : k) := by
  rw [mat_leftUnitor_hom]
  rfl

/-- The right unitor `δ_g ⊗ 𝟙 ≅ δ_g` is the scalar `ω g 1 1`. -/
theorem rightUnitor_single (g : G) :
    mat (ρ_ (single k ω g)).hom (PUnit.unit, PUnit.unit) PUnit.unit = (ω.1 g 1 1 : k) := by
  rw [mat_rightUnitor_hom]
  rfl

/-- The unitors of all objects are the plain identifications of bases, with no scalars,
exactly when the cocycle is normalized. -/
theorem unitors_eq_mono_one_iff :
    (∀ X : VecG k ω,
      (λ_ X).hom = mono (Equiv.punitProd X.ι) (degPreserving_punitProd X) (fun _ => 1) ∧
      (ρ_ X).hom = mono (Equiv.prodPUnit X.ι) (degPreserving_prodPUnit X) (fun _ => 1)) ↔
      groupCohomology.IsNormalizedMulCocycle₃ ω.1 := by
  constructor
  · intro h
    refine ⟨ω.2, fun g g' => ?_⟩
    have h1 := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) PUnit.unit) (h (single k ω g')).1
    have h2 := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) PUnit.unit) (h (single k ω g)).2
    simp only [mat_mono_apply] at h1 h2
    rw [leftUnitor_single] at h1
    rw [rightUnitor_single] at h2
    have h1' : (ω.1 1 1 g')⁻¹ = 1 := Units.ext (by simpa using h1)
    have h2' : ω.1 g 1 1 = 1 := Units.ext (by simpa using h2)
    rw [groupCohomology.IsMulCocycle₃B.map_one_mid ω.2, h2', inv_eq_one.mp h1', one_mul]
  · rintro ⟨-, h⟩ X
    constructor
    · rw [leftUnitor_hom_eq]
      exact mono_congr (fun _ => rfl) (fun p => by rw [h 1 (X.deg p.2)]; simp)
    · rw [rightUnitor_hom_eq]
      exact mono_congr (fun _ => rfl) (fun p => by rw [h (X.deg p.1) 1]; simp)

/-- The triangle identity on `δ_g` and `δ_h`: its two sides are the scalars
`ω g 1 h * (ω 1 1 h)⁻¹` and `ω g 1 1`, so the identity says that
`ω g 1 h = ω g 1 1 * ω 1 1 h`. -/
theorem triangle_single (g h : G) :
    mat ((α_ (single k ω g) (𝟙_ (VecG k ω)) (single k ω h)).hom ≫
        single k ω g ◁ (λ_ (single k ω h)).hom)
      ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit) =
        (ω.1 g 1 h : k) * (((ω.1 1 1 h)⁻¹ : kˣ) : k) ∧
    mat ((ρ_ (single k ω g)).hom ▷ single k ω h)
      ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit) = (ω.1 g 1 1 : k) ∧
    ω.1 g 1 h = ω.1 g 1 1 * ω.1 1 1 h := by
  refine ⟨?_, ?_, groupCohomology.IsMulCocycle₃B.map_one_mid ω.2 g h⟩
  · rw [mat_associator_hom_comp, mat_whiskerLeft, mat_leftUnitor_hom, if_pos rfl, if_pos rfl]
    rfl
  · rw [mat_whiskerRight, mat_rightUnitor_hom, if_pos rfl, if_pos rfl]

end Structure

/-! ### Every object is a direct sum of objects `δ_g` -/

section Additivity

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The inclusion of the summand `δ_g` spanned by the basis vector `i` of degree `g`. -/
def incl (X : VecG k ω) (i : X.ι) : single k ω (X.deg i) ⟶ X :=
  ofMat (Matrix.of fun _ j => if i = j then 1 else 0) (by
    intro _ j h
    have hij : i ≠ j := fun hij => h (congrArg X.deg hij)
    simp [hij])

/-- The projection to the summand `δ_g` spanned by the basis vector `i` of degree `g`. -/
def proj (X : VecG k ω) (i : X.ι) : X ⟶ single k ω (X.deg i) :=
  ofMat (Matrix.of fun j _ => if i = j then 1 else 0) (by
    intro j _ h
    have hij : i ≠ j := fun hij => h (congrArg X.deg hij.symm)
    simp [hij])

theorem mat_incl (X : VecG k ω) (i : X.ι) (u : PUnit) (j : X.ι) :
    mat (incl X i) u j = if i = j then 1 else 0 := rfl

theorem mat_proj (X : VecG k ω) (i : X.ι) (j : X.ι) (u : PUnit) :
    mat (proj X i) j u = if i = j then 1 else 0 := rfl

theorem mat_sum {X Y : VecG k ω} {α : Type*} (s : Finset α) (f : α → (X ⟶ Y)) :
    mat (∑ a ∈ s, f a) = ∑ a ∈ s, mat (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, mat_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mat_add, ih]

/-- The inclusion of a summand followed by its projection is the identity of `δ_g`. -/
theorem incl_proj (X : VecG k ω) (i : X.ι) : incl X i ≫ proj X i = 𝟙 _ := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [mat_comp_apply, mat_id]
  simp [mat_incl, mat_proj]

/-- The inclusion of a summand followed by the projection to another summand is zero. -/
theorem incl_proj_of_ne (X : VecG k ω) {i j : X.ι} (hij : i ≠ j) :
    incl X i ≫ proj X j = 0 := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [mat_comp_apply, mat_zero]
  simp [mat_incl, mat_proj, hij]

/-- Every object is the direct sum of the objects `δ_g` spanned by its basis vectors: the
projections followed by the inclusions add up to the identity. -/
theorem sum_proj_incl (X : VecG k ω) : ∑ i, proj X i ≫ incl X i = 𝟙 X := by
  apply hom_ext
  intro a b
  have h : ∀ c, mat (proj X c ≫ incl X c) a b = if c = a then (if c = b then 1 else 0) else 0 := by
    intro c
    rw [mat_comp_apply]
    simp only [mat_incl, mat_proj, Finset.univ_unique, Finset.sum_singleton]
    by_cases h1 : c = a <;> by_cases h2 : c = b <;> simp [h1, h2]
  rw [mat_sum, mat_id, Matrix.sum_apply]
  simp only [h]
  simp [Matrix.one_apply]

/-- The object with the empty basis is a zero object. -/
theorem isZero_empty :
    Limits.IsZero (Obj.of k ω PEmpty (fun e => e.elim) : VecG k ω) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply hom_ext
  intro i
  exact i.elim

/-- Over a field, a nonzero endomorphism of `δ_g` is an isomorphism. -/
theorem isIso_of_ne_zero {K : Type u} [Field K] {ω : groupCohomology.mulCocycles₃ G Kˣ}
    (g : G) (f : single K ω g ⟶ single K ω g) (hf : f ≠ 0) : IsIso f := by
  have hc : mat f PUnit.unit PUnit.unit ≠ 0 := by
    intro h
    apply hf
    rw [end_single K ω g f, h, zero_smul]
  refine ⟨⟨(mat f PUnit.unit PUnit.unit)⁻¹ • 𝟙 _, ?_, ?_⟩⟩
  · apply hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [mat_comp_apply, mat_id]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [mat_smul, mat_id]
    simp [hc]
  · apply hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [mat_comp_apply, mat_id]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [mat_smul, mat_id]
    simp [hc]

end Additivity

/-! ### Morphisms are the linear maps that preserve the grading -/

section Graded

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {X Y Z : VecG k ω}

/-- The homogeneous component of degree `g` of the free module on the basis of `X`: the
coordinate vectors supported on the basis vectors of degree `g`. -/
def component (X : VecG k ω) (g : G) : Submodule k (X.ι → k) where
  carrier := {v | ∀ i, X.deg i ≠ g → v i = 0}
  add_mem' := fun hv hw i hi => by simp [hv i hi, hw i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c v hv i hi => by simp [hv i hi]

theorem mem_component {X : VecG k ω} {g : G} {v : X.ι → k} :
    v ∈ component X g ↔ ∀ i, X.deg i ≠ g → v i = 0 := Iff.rfl

/-- The linear map of a morphism on coordinate vectors: a row vector times the matrix. -/
def toLin (f : X ⟶ Y) : (X.ι → k) →ₗ[k] (Y.ι → k) :=
  Matrix.vecMulLinear (mat f)

theorem toLin_apply (f : X ⟶ Y) (v : X.ι → k) (j : Y.ι) :
    toLin f v j = ∑ i, v i * mat f i j := rfl

theorem toLin_single (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    toLin f (Pi.single i 1) j = mat f i j := by
  rw [toLin_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The basis vector `i` lies in the component of its degree. -/
theorem single_mem_component (X : VecG k ω) (i : X.ι) :
    Pi.single i (1 : k) ∈ component X (X.deg i) := by
  intro j hj
  have hji : j ≠ i := fun h => hj (congrArg X.deg h)
  simp [hji]

/-- Every coordinate vector is a sum of homogeneous vectors. -/
theorem iSup_component (X : VecG k ω) : ⨆ g, component X g = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun i _ => ?_
  apply Submodule.mem_iSup_of_mem (X.deg i)
  have h : Pi.single i (v i) = v i • Pi.single i (1 : k) := by
    ext j
    simp [Pi.single_apply]
  rw [h]
  exact Submodule.smul_mem _ _ (single_mem_component X i)

/-- The identity morphism acts as the identity map. -/
theorem toLin_id (X : VecG k ω) : toLin (𝟙 X) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext j
  rw [toLin_apply, mat_id]
  simp [Matrix.one_apply]

/-- Composition of morphisms is composition of linear maps. -/
theorem toLin_comp (f : X ⟶ Y) (g : Y ⟶ Z) : toLin (f ≫ g) = (toLin g).comp (toLin f) := by
  apply LinearMap.ext
  intro v
  exact (Matrix.vecMul_vecMul v (mat f) (mat g)).symm

/-- The linear map of a morphism preserves the grading. -/
theorem toLin_mem_component (f : X ⟶ Y) (g : G) {v : X.ι → k} (hv : v ∈ component X g) :
    toLin f v ∈ component Y g := by
  intro j hj
  rw [toLin_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : X.deg i = g
  · rw [mat_eq_zero f (by rw [hi]; exact fun h => hj h.symm), mul_zero]
  · rw [hv i hi, zero_mul]

/-- Morphisms are exactly the linear maps that preserve the grading: every linear map
between the free modules that sends each homogeneous component to the component of the same
degree is the linear map of a unique morphism. -/
theorem existsUnique_toLin_eq (φ : (X.ι → k) →ₗ[k] (Y.ι → k))
    (hφ : ∀ g, ∀ v ∈ component X g, φ v ∈ component Y g) : ∃! f : X ⟶ Y, toLin f = φ := by
  refine ⟨ofMat (Matrix.of fun i j => φ (Pi.single i 1) j) ?_, ?_, ?_⟩
  · intro i j hij
    exact hφ (X.deg i) _ (single_mem_component X i) j (fun h => hij h.symm)
  · apply LinearMap.pi_ext'
    intro i
    apply LinearMap.ext_ring
    funext j
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    exact toLin_single _ i j
  · intro f hf
    apply hom_ext
    intro i j
    rw [← toLin_single f i j, hf]
    rfl

/-- Over a field, every finite-dimensional `G`-graded vector space is, as a graded space, the
free graded module on the basis of an object: there is a linear isomorphism from the
coordinate space of an object that carries each homogeneous component onto the component of
the same degree. -/
theorem exists_linearEquiv_map_component {K : Type u} [Field K] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G Kˣ) {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [DecidableEq G] (𝒱 : G → Submodule K V)
    (h : DirectSum.IsInternal 𝒱) :
    ∃ (X : VecG K ω) (e : (X.ι → K) ≃ₗ[K] V), ∀ g, (component X g).map e.toLinearMap = 𝒱 g := by
  classical
  let v : ∀ g, Module.Basis (Fin (Module.finrank K (𝒱 g))) K (𝒱 g) := fun g =>
    Module.finBasis K (𝒱 g)
  let b := h.collectedBasis v
  have : Fintype (Σ g : G, Fin (Module.finrank K (𝒱 g))) :=
    FiniteDimensional.fintypeBasisIndex b
  let n := Fintype.card (Σ g : G, Fin (Module.finrank K (𝒱 g)))
  let eqv : (Σ g : G, Fin (Module.finrank K (𝒱 g))) ≃ Fin n := Fintype.equivFin _
  let X : VecG K ω := Obj.of K ω (Fin n) (fun a => (eqv.symm a).1)
  let e : (Fin n → K) ≃ₗ[K] V := (b.reindex eqv).equivFun.symm
  refine ⟨X, e, fun g => ?_⟩
  have hb : ∀ s : Σ g : G, Fin (Module.finrank K (𝒱 g)), b s ∈ 𝒱 s.1 :=
    fun s => h.collectedBasis_mem v s
  have he : ∀ w : Fin n → K, e w = ∑ a, w a • b (eqv.symm a) := by
    intro w
    simp [e, Module.Basis.equivFun_symm_apply]
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    rw [LinearEquiv.coe_coe, he]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : (eqv.symm a).1 = g
    · exact Submodule.smul_mem _ _ (ha ▸ hb (eqv.symm a))
    · rw [hw a ha, zero_smul]
      exact Submodule.zero_mem _
  · intro x hx
    refine ⟨e.symm x, ?_, by simp⟩
    intro a ha
    have h1 : e.symm x a = b.repr x (eqv.symm a) := by
      simp [e]
    have h2 : x = ∑ j, (v g).repr ⟨x, hx⟩ j • b ⟨g, j⟩ := by
      have h3 : ((∑ j, (v g).repr ⟨x, hx⟩ j • v g j : 𝒱 g) : V) = x :=
        congrArg Subtype.val ((v g).sum_repr ⟨x, hx⟩)
      have hb' : ∀ j, b ⟨g, j⟩ = (v g j : V) := fun j => by
        simp [b, DirectSum.IsInternal.collectedBasis_coe]
      refine h3.symm.trans ?_
      simp only [Submodule.coe_sum, Submodule.coe_smul, hb']
    rw [h1, h2, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    have hne : (⟨g, j⟩ : Σ g : G, Fin (Module.finrank K (𝒱 g))) ≠ eqv.symm a :=
      fun hs => ha (congrArg Sigma.fst hs).symm
    rw [if_neg hne, smul_zero]

end Graded

/-! ### Graded dimensions -/

section Dimensions

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- Every finitely supported family of natural numbers is the family of graded dimensions of
an object: the numbers of basis vectors of each degree. -/
theorem exists_card_fibre (n : G →₀ ℕ) :
    ∃ X : VecG k ω, ∀ g, Nat.card {i : X.ι // X.deg i = g} = n g := by
  classical
  let e : Fin n.support.card ≃ n.support := n.support.equivFin.symm
  refine ⟨(Obj.of k ω (Σ a : Fin n.support.card, Fin (n (e a))) (fun p => (e p.1 : G)) :
    VecG k ω), fun g => ?_⟩
  change Nat.card {i : Σ a : Fin n.support.card, Fin (n (e a)) // (e i.1 : G) = g} = n g
  have E : {i : Σ a : Fin n.support.card, Fin (n (e a)) // (e i.1 : G) = g} ≃
      {i : Σ x : n.support, Fin (n x) // (i.1 : G) = g} :=
    Equiv.subtypeEquiv (Equiv.sigmaCongrLeft (β := fun x : n.support => Fin (n x)) e)
      (fun _ => Iff.rfl)
  rw [Nat.card_congr E]
  by_cases hg : g ∈ n.support
  · have e' : {i : Σ x : n.support, Fin (n x) // (i.1 : G) = g} ≃ Fin (n g) :=
      { toFun := fun i => Fin.cast (by rw [i.2]) i.1.2
        invFun := fun j => ⟨⟨⟨g, hg⟩, j⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨⟨x, hx⟩, j⟩, rfl⟩
          rfl
        right_inv := fun j => rfl }
    rw [Nat.card_congr e', Nat.card_eq_fintype_card, Fintype.card_fin]
  · have : IsEmpty {i : Σ x : n.support, Fin (n x) // (i.1 : G) = g} :=
      ⟨fun i => hg (i.2 ▸ i.1.1.2)⟩
    rw [Nat.card_of_isEmpty]
    exact (Finsupp.notMem_support_iff.mp hg).symm

/-- The graded dimensions of a tensor product, for a finite group: the number of basis
vectors of degree `g` of `X ⊗ Y` is the sum over `x` of the products of the numbers of basis
vectors of `X` of degree `x` and of `Y` of degree `x⁻¹ * g`. -/
theorem card_fibre_tensor [Fintype G] (X Y : VecG k ω) (g : G) :
    Nat.card {p : (X ⊗ Y).ι // (X ⊗ Y).deg p = g} =
      ∑ x : G, Nat.card {i : X.ι // X.deg i = x} * Nat.card {j : Y.ι // Y.deg j = x⁻¹ * g} := by
  have e : {p : X.ι × Y.ι // X.deg p.1 * Y.deg p.2 = g} ≃
      Σ x : G, {i : X.ι // X.deg i = x} × {j : Y.ι // Y.deg j = x⁻¹ * g} :=
    { toFun := fun p => ⟨X.deg p.1.1, ⟨p.1.1, rfl⟩, ⟨p.1.2, eq_inv_mul_of_mul_eq p.2⟩⟩
      invFun := fun s => ⟨(s.2.1.1, s.2.2.1), by rw [s.2.1.2, s.2.2.2]; simp⟩
      left_inv := fun p => rfl
      right_inv := by
        rintro ⟨x, ⟨i, rfl⟩, ⟨j, hj⟩⟩
        rfl }
  change Nat.card {p : X.ι × Y.ι // X.deg p.1 * Y.deg p.2 = g} = _
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_prod]

/-- The unit object has one basis vector, of degree `1`. -/
theorem card_fibre_unit :
    Nat.card {u : (𝟙_ (VecG k ω)).ι // (𝟙_ (VecG k ω)).deg u = 1} = 1 := by
  have : Unique {u : (𝟙_ (VecG k ω)).ι // (𝟙_ (VecG k ω)).deg u = 1} :=
    { default := ⟨PUnit.unit, rfl⟩
      uniq := fun _ => Subtype.ext rfl }
  exact Nat.card_unique

/-- Over a nonzero ring, two objects are isomorphic exactly when they have the same graded
dimensions, the same number of basis vectors in every degree: the choice of a homogeneous
basis does not matter. -/
theorem nonempty_iso_iff_card_fibre_eq [Nontrivial k] (X Y : VecG k ω) :
    Nonempty (X ≅ Y) ↔
      ∀ g, Nat.card {i : X.ι // X.deg i = g} = Nat.card {j : Y.ι // Y.deg j = g} := by
  classical
  constructor
  · rintro ⟨f⟩ g
    have key : ∀ {X Y : VecG k ω} (f : X ⟶ Y) (f' : Y ⟶ X) (i : X.ι) (_ : X.deg i = g)
        (l : X.ι), ∑ j : {j : Y.ι // Y.deg j = g}, mat f i j.1 * mat f' j.1 l =
          mat (f ≫ f') i l := by
      intro X Y f f' i hi l
      rw [mat_comp_apply, ← Finset.sum_subtype (Finset.univ.filter fun j => Y.deg j = g)
        (fun j => by simp) (fun j => mat f i j * mat f' j l)]
      refine Finset.sum_filter_of_ne fun j _ hj => ?_
      by_contra hne
      exact hj (by rw [mat_eq_zero f (fun h => hne (h ▸ hi)), zero_mul])
    let M : Matrix {i : X.ι // X.deg i = g} {j : Y.ι // Y.deg j = g} k :=
      Matrix.of fun i j => mat f.hom i.1 j.1
    let N : Matrix {j : Y.ι // Y.deg j = g} {i : X.ι // X.deg i = g} k :=
      Matrix.of fun j i => mat f.inv j.1 i.1
    have hMN : M * N = 1 := by
      ext i i'
      rw [Matrix.mul_apply]
      change ∑ j : {j : Y.ι // Y.deg j = g}, mat f.hom i.1 j.1 * mat f.inv j.1 i'.1 = _
      rw [key f.hom f.inv i.1 i.2 i'.1, f.hom_inv_id, mat_id, Matrix.one_apply,
        Matrix.one_apply]
      simp [Subtype.ext_iff]
    have hNM : N * M = 1 := by
      ext j j'
      rw [Matrix.mul_apply]
      change ∑ i : {i : X.ι // X.deg i = g}, mat f.inv j.1 i.1 * mat f.hom i.1 j'.1 = _
      rw [key f.inv f.hom j.1 j.2 j'.1, f.inv_hom_id, mat_id, Matrix.one_apply,
        Matrix.one_apply]
      simp [Subtype.ext_iff]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Matrix.square_of_invertible M N hMN hNM
  · intro h
    have e : ∀ g, {i : X.ι // X.deg i = g} ≃ {j : Y.ι // Y.deg j = g} :=
      fun g => Classical.choice (Finite.card_eq.mp (h g))
    exact ⟨monoIso (Equiv.ofFiberEquiv e) (fun i => Equiv.ofFiberEquiv_map e i) (fun _ => 1)⟩

end Dimensions

/-! ### Cohomologous cocycles give equivalent monoidal categories -/

section Cohomologous

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} (ω' : groupCohomology.mulCocycles₃ G kˣ)

/-- The same basis, read as an object of the category of another cocycle. -/
abbrev relabelObj (X : VecG k ω) : VecG k ω' := Obj.of k ω' X.ι X.deg

/-- The same matrix, read as a morphism of the category of another cocycle. -/
def relabelMap {X Y : VecG k ω} (f : X ⟶ Y) : relabelObj ω' X ⟶ relabelObj ω' Y :=
  ofMat (X := relabelObj ω' X) (Y := relabelObj ω' Y) (mat f) (preservesDeg_mat f)

/-- Relabelling a morphism does not change its matrix. -/
theorem mat_relabelMap {X Y : VecG k ω} (f : X ⟶ Y) : mat (relabelMap ω' f) = mat f := rfl

/-- A degree-preserving bijection of bases stays degree-preserving after relabelling. -/
theorem degPreserving_relabel {X Y : VecG k ω} {e : X.ι ≃ Y.ι}
    (he : Obj.DegPreserving X Y e) :
    Obj.DegPreserving (relabelObj ω' X) (relabelObj ω' Y) e := he

/-- Relabelling a monomial morphism gives the monomial morphism with the same bijection and
the same scalars. -/
theorem relabelMap_mono {X Y : VecG k ω} (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e)
    (s : X.ι → k) :
    relabelMap ω' (mono e he s) =
      mono (X := relabelObj ω' X) (Y := relabelObj ω' Y) e (degPreserving_relabel ω' he) s :=
  rfl

variable {ω'} (ψ : G → G → kˣ)

/-- The identity of pairs of basis vectors preserves degrees between the tensor product of
the relabelled objects and the relabelled tensor product. -/
theorem degPreserving_tensorator (X Y : VecG k ω) :
    Obj.DegPreserving (relabelObj ω' X ⊗ relabelObj ω' Y) (relabelObj ω' (X ⊗ Y))
      (Equiv.refl (X.ι × Y.ι)) :=
  fun _ => rfl

/-- The identity of the one-point basis preserves degrees between the unit object and the
relabelled unit object. -/
theorem degPreserving_unitComparison :
    Obj.DegPreserving (𝟙_ (VecG k ω')) (relabelObj ω' (𝟙_ (VecG k ω))) (Equiv.refl PUnit) :=
  fun _ => rfl

/-- The tensorator of the relabelling: the scalar `ψ g h` on `δ_g ⊗ δ_h`. -/
def tensorator (X Y : VecG k ω) :
    relabelObj ω' X ⊗ relabelObj ω' Y ≅ relabelObj ω' (X ⊗ Y) :=
  monoIso (Equiv.refl (X.ι × Y.ι)) (degPreserving_tensorator X Y)
    (fun p => ψ (X.deg p.1) (Y.deg p.2))

/-- The unit comparison of the relabelling: the scalar `(ψ 1 1)⁻¹`. -/
def unitComparison : 𝟙_ (VecG k ω') ≅ relabelObj ω' (𝟙_ (VecG k ω)) :=
  monoIso (Equiv.refl PUnit) degPreserving_unitComparison (fun _ => (ψ 1 1)⁻¹)

/-- The tensorator is the monomial morphism of the identity bijection with scalars
`ψ g h`. -/
theorem tensorator_hom (X Y : VecG k ω) :
    (tensorator (ω' := ω') ψ X Y).hom =
      mono (X := relabelObj ω' X ⊗ relabelObj ω' Y) (Y := relabelObj ω' (X ⊗ Y))
        (Equiv.refl (X.ι × Y.ι)) (degPreserving_tensorator X Y)
        (fun p => (ψ (X.deg p.1) (Y.deg p.2) : k)) := rfl

/-- The unit comparison is the monomial morphism of the identity bijection with scalar
`(ψ 1 1)⁻¹`. -/
theorem unitComparison_hom :
    (unitComparison (ω := ω) (ω' := ω') ψ).hom =
      mono (X := 𝟙_ (VecG k ω')) (Y := relabelObj ω' (𝟙_ (VecG k ω)))
        (Equiv.refl PUnit) degPreserving_unitComparison
        (fun _ => (((ψ 1 1)⁻¹ : kˣ) : k)) := rfl

/-- The tensorator is natural in its first argument. -/
theorem tensorator_natural_left {X Y : VecG k ω} (f : X ⟶ Y) (Z : VecG k ω) :
    relabelMap ω' f ▷ relabelObj ω' Z ≫ (tensorator ψ Y Z).hom =
      (tensorator ψ X Z).hom ≫ relabelMap ω' (f ▷ Z) := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨i', j'⟩
  rw [tensorator_hom, tensorator_hom, mat_comp_mono, mat_mono_comp, mat_whiskerRight,
    mat_relabelMap, mat_relabelMap, mat_whiskerRight]
  change (if j = j' then mat f i i' else 0) * (ψ (Y.deg i') (Z.deg j') : k) =
    (ψ (X.deg i) (Z.deg j) : k) * (if j = j' then mat f i i' else 0)
  by_cases hj : j = j'
  · by_cases hi : X.deg i = Y.deg i'
    · rw [if_pos hj, hi, hj, mul_comm]
    · rw [if_pos hj, mat_eq_zero f hi, zero_mul, mul_zero]
  · rw [if_neg hj, zero_mul, mul_zero]

/-- The tensorator is natural in its second argument. -/
theorem tensorator_natural_right (Z : VecG k ω) {X Y : VecG k ω} (f : X ⟶ Y) :
    relabelObj ω' Z ◁ relabelMap ω' f ≫ (tensorator ψ Z Y).hom =
      (tensorator ψ Z X).hom ≫ relabelMap ω' (Z ◁ f) := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨i', j'⟩
  rw [tensorator_hom, tensorator_hom, mat_comp_mono, mat_mono_comp, mat_whiskerLeft,
    mat_relabelMap, mat_relabelMap, mat_whiskerLeft]
  change (if i = i' then mat f j j' else 0) * (ψ (Z.deg i') (Y.deg j') : k) =
    (ψ (Z.deg i) (X.deg j) : k) * (if i = i' then mat f j j' else 0)
  by_cases hi : i = i'
  · by_cases hj : X.deg j = Y.deg j'
    · rw [if_pos hi, hj, hi, mul_comm]
    · rw [if_pos hi, mat_eq_zero f hj, zero_mul, mul_zero]
  · rw [if_neg hi, zero_mul, mul_zero]

variable (h : ∀ a b c, ω'.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c)

include h

/-- The tensorator carries the associator of `ω` to the associator of `ω'` when the two
cocycles differ by the coboundary of `ψ`. -/
theorem tensorator_associativity (X Y Z : VecG k ω) :
    (tensorator (ω' := ω') ψ X Y).hom ▷ relabelObj ω' Z ≫ (tensorator ψ (X ⊗ Y) Z).hom ≫
        relabelMap ω' (α_ X Y Z).hom =
      (α_ (relabelObj ω' X) (relabelObj ω' Y) (relabelObj ω' Z)).hom ≫
        relabelObj ω' X ◁ (tensorator ψ Y Z).hom ≫ (tensorator ψ X (Y ⊗ Z)).hom := by
  rw [tensorator_hom, tensorator_hom, tensorator_hom, tensorator_hom, associator_hom_eq,
    associator_hom_eq, relabelMap_mono, mono_whiskerRight, whiskerLeft_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨i, j⟩, l⟩
  have h' := congrArg (fun x : kˣ => (x : k)) (h (X.deg i) (Y.deg j) (Z.deg l))
  simp only [Units.val_mul] at h'
  change (ψ (X.deg i) (Y.deg j) : k) * ((ψ (X.deg i * Y.deg j) (Z.deg l) : k) *
      (ω.1 (X.deg i) (Y.deg j) (Z.deg l) : k)) =
    (ω'.1 (X.deg i) (Y.deg j) (Z.deg l) : k) * ((ψ (Y.deg j) (Z.deg l) : k) *
      (ψ (X.deg i) (Y.deg j * Z.deg l) : k))
  rw [← mul_assoc, ← mul_assoc, h']
  ring

/-- The tensorator and the unit comparison carry the left unitor of `ω` to the left unitor of
`ω'`. -/
theorem tensorator_left_unitality (X : VecG k ω) :
    (λ_ (relabelObj ω' X)).hom =
      (unitComparison (ω := ω) ψ).hom ▷ relabelObj ω' X ≫
        (tensorator ψ (𝟙_ (VecG k ω)) X).hom ≫ relabelMap ω' (λ_ X).hom := by
  rw [tensorator_hom, unitComparison_hom, leftUnitor_hom_eq, leftUnitor_hom_eq,
    relabelMap_mono, mono_whiskerRight, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨u, i⟩
  have h1 : ω'.1 1 1 (X.deg i) * ψ 1 (X.deg i) = ω.1 1 1 (X.deg i) * ψ 1 1 := by
    have h0 := h 1 1 (X.deg i)
    rw [one_mul, one_mul] at h0
    exact mul_right_cancel h0
  have h2 : (ω'.1 1 1 (X.deg i))⁻¹ = (ψ 1 1)⁻¹ * (ψ 1 (X.deg i) * (ω.1 1 1 (X.deg i))⁻¹) := by
    rw [eq_mul_inv_of_mul_eq h1]
    simp only [mul_inv_rev, inv_inv]
    exact mul_left_comm _ _ _
  have h3 := congrArg (fun x : kˣ => (x : k)) h2
  simp only [Units.val_mul] at h3
  exact h3

/-- The tensorator and the unit comparison carry the right unitor of `ω` to the right unitor
of `ω'`. -/
theorem tensorator_right_unitality (X : VecG k ω) :
    (ρ_ (relabelObj ω' X)).hom =
      relabelObj ω' X ◁ (unitComparison (ω := ω) ψ).hom ≫
        (tensorator ψ X (𝟙_ (VecG k ω))).hom ≫ relabelMap ω' (ρ_ X).hom := by
  rw [tensorator_hom, unitComparison_hom, rightUnitor_hom_eq, rightUnitor_hom_eq,
    relabelMap_mono, whiskerLeft_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨i, u⟩
  have h1 : ω'.1 (X.deg i) 1 1 * ψ 1 1 = ω.1 (X.deg i) 1 1 * ψ (X.deg i) 1 := by
    have h0 := h (X.deg i) 1 1
    rw [mul_one, mul_one] at h0
    exact mul_right_cancel h0
  have h2 : ω'.1 (X.deg i) 1 1 = (ψ 1 1)⁻¹ * (ψ (X.deg i) 1 * ω.1 (X.deg i) 1 1) := by
    rw [eq_inv_mul_iff_mul_eq, mul_comm (ψ 1 1), h1, mul_comm]
  have h3 := congrArg (fun x : kˣ => (x : k)) h2
  simp only [Units.val_mul] at h3
  exact h3

/-- Relabelling along cohomologous cocycles, as a functor. -/
def relabel : VecG k ω ⥤ VecG k ω' where
  obj := relabelObj ω'
  map f := relabelMap ω' f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Cohomologous cocycles give equivalent monoidal categories: if `ω'` differs from `ω` by the
coboundary of a 2-cochain `ψ`, then there is a `k`-linear monoidal equivalence
`Vec_G^ω ≌ Vec_G^ω'` that sends each `δ_g` to `δ_g`. -/
theorem exists_monoidal_equivalence_of_cohomologous :
    ∃ (F : VecG k ω ⥤ VecG k ω') (_ : F.Monoidal), F.IsEquivalence ∧
      (∀ g, F.obj (single k ω g) = single k ω' g) ∧
      ∀ (X Y : VecG k ω) (c : k) (f f' : X ⟶ Y),
        F.map (c • f + f') = c • F.map f + F.map f' := by
  refine ⟨relabel, Functor.CoreMonoidal.toMonoidal
    { εIso := unitComparison ψ
      μIso := tensorator ψ
      μIso_hom_natural_left := fun f Z => tensorator_natural_left ψ f Z
      μIso_hom_natural_right := fun Z f => tensorator_natural_right ψ Z f
      associativity := tensorator_associativity ψ h
      left_unitality := tensorator_left_unitality ψ h
      right_unitality := tensorator_right_unitality ψ h }, ?_, fun _ => rfl,
    fun _ _ _ _ _ => rfl⟩
  exact
    { faithful := ⟨fun {_ _} _ _ hfg => hom_ext fun i j =>
        congrFun (congrFun (congrArg mat hfg) i) j⟩
      full := ⟨fun {X Y} g => ⟨ofMat (X := X) (Y := Y) (mat g) (preservesDeg_mat g), rfl⟩⟩
      essSurj := ⟨fun Y => ⟨relabelObj ω Y, ⟨Iso.refl Y⟩⟩⟩ }

end Cohomologous

/-! ### Explicit groups and cocycles -/

section Explicit

/-- For the trivial group every matrix is a morphism: the category is that of matrices. -/
theorem mat_surjective_of_subsingleton {k : Type u} [CommRing k] {G : Type v} [Group G]
    [Subsingleton G] {ω : groupCohomology.mulCocycles₃ G kˣ} (X Y : VecG k ω) :
    Function.Surjective (mat : (X ⟶ Y) → Matrix X.ι Y.ι k) :=
  fun M => ⟨ofMat M fun _ _ h => absurd (Subsingleton.elim _ _) h, rfl⟩

/-- The generator `a` of the group with two elements. -/
def gen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The unit `2` of `ZMod 5`, with inverse `3`. -/
def two : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- The function on the group with two elements with the values `1` at the identity and `2`
at the generator. -/
def weight (g : Multiplicative (ZMod 2)) : (ZMod 5)ˣ := if g = 1 then 1 else two

/-- The 3-cocycle `(g, h, m) ↦ c h * (c (g * h))⁻¹ * (c (h * m) * (c h)⁻¹)` on the group with
two elements, for the function `c = weight` with values in the units of `ZMod 5`. Its values
at `(a, a, 1)` and `(1, 1, a)` are `2` and its value at `(a, 1, 1)` is `3`, so it is neither
normalized nor equal to its inverse. -/
def twisted : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  ⟨fun g h m => weight h * (weight (g * h))⁻¹ * (weight (h * m) * (weight h)⁻¹),
    groupCohomology.isMulCocycle₃_pair weight weight⟩

/-- The cocycle `twisted` is the explicit cocycle of the same name among the examples of
3-cocycles. -/
theorem twisted_eq : twisted = groupCohomology.CocycleExamples.twisted := rfl

/-- For the group with two elements and generator `a`, `δ_a ⊗ δ_a` is isomorphic to the
unit object. -/
theorem single_gen_tensor_single_gen :
    Nonempty (single (ZMod 5) twisted gen ⊗ single (ZMod 5) twisted gen ≅
      𝟙_ (VecG (ZMod 5) twisted)) := by
  have h : (1 : Multiplicative (ZMod 2)) = gen * gen := by decide
  exact ⟨monoIso (Equiv.prodPUnit PUnit) (fun _ => h) (fun _ => 1)⟩

/-- For the cocycle `twisted` on the group with generator `a`, the associator of
`(δ_a ⊗ δ_a) ⊗ δ_1` is the scalar `2` of `ZMod 5`, the value of the cocycle at `(a, a, 1)`. -/
theorem associator_twisted :
    mat (α_ (single (ZMod 5) twisted gen) (single (ZMod 5) twisted gen)
      (single (ZMod 5) twisted 1)).hom
      ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit) = 2 := by
  rw [associator_single]
  decide

/-- For the cocycle `twisted`, the left unitor of `δ_a` is the scalar `3` of `ZMod 5`, the
inverse of the value `2` of the cocycle at `(1, 1, a)`. -/
theorem leftUnitor_twisted :
    mat (λ_ (single (ZMod 5) twisted gen)).hom (PUnit.unit, PUnit.unit) PUnit.unit = 3 := by
  rw [leftUnitor_single]
  decide

/-- For the cocycle `twisted`, the right unitor of `δ_a` is the scalar `3` of `ZMod 5`, the
value of the cocycle at `(a, 1, 1)`. -/
theorem rightUnitor_twisted :
    mat (ρ_ (single (ZMod 5) twisted gen)).hom (PUnit.unit, PUnit.unit) PUnit.unit = 3 := by
  rw [rightUnitor_single]
  decide

/-- The 3-cocycle on the group with two elements, with values in the units of `ZMod 5`, whose
value is `-1` at `(a, a, a)` and `1` at every other triple. It is normalized. -/
def signed : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  ⟨fun g h m => if g = gen ∧ h = gen ∧ m = gen then -1 else 1,
    groupCohomology.CocycleExamples.signedFun_isMulCocycle₃⟩

/-- The cocycle `signed` is the explicit cocycle of the same name among the examples of
3-cocycles. -/
theorem signed_eq : signed = groupCohomology.CocycleExamples.signed := rfl

/-- For the cocycle `signed` on the group with generator `a`, the associator of
`(δ_a ⊗ δ_a) ⊗ δ_a` is the scalar `-1` of `ZMod 5`, the value of the cocycle at `(a, a, a)`,
and this sign cannot be removed by rescaling: `signed` is not cohomologous to the trivial
cocycle, that is, no 2-cochain `ψ` satisfies the hypothesis of
`exists_monoidal_equivalence_of_cohomologous` for `signed` and the cocycle with constant
value `1`. -/
theorem associator_signed :
    mat (α_ (single (ZMod 5) signed gen) (single (ZMod 5) signed gen)
      (single (ZMod 5) signed gen)).hom
      ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit) = -1 ∧
    ¬ ∃ ψ : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → (ZMod 5)ˣ,
      ∀ a b c, signed.1 a b c * ψ b c * ψ a (b * c) = ψ a b * ψ (a * b) c := by
  refine ⟨by rw [associator_single]; decide, ?_⟩
  rintro ⟨ψ, h⟩
  have h1 := h gen gen gen
  have h2 := h gen 1 gen
  have e : gen * gen = 1 := by decide
  have s1 : signed.1 gen gen gen = -1 := by decide
  have s2 : signed.1 gen 1 gen = 1 := by decide
  rw [e, s1] at h1
  rw [s2, one_mul, one_mul, mul_one] at h2
  have h3 : ψ 1 gen = ψ gen 1 := mul_right_cancel h2
  rw [h3] at h1
  have h4 : (-1 : (ZMod 5)ˣ) * ψ gen gen = 1 * ψ gen gen :=
    (mul_right_cancel h1).trans (one_mul _).symm
  exact absurd (mul_right_cancel h4) (by decide)

/-- The cocycle `signed` is normalized: both unitors of `δ_a` are the scalar `1` of `ZMod 5`,
so that they carry no scalar. -/
theorem unitors_signed :
    mat (λ_ (single (ZMod 5) signed gen)).hom (PUnit.unit, PUnit.unit) PUnit.unit = 1 ∧
    mat (ρ_ (single (ZMod 5) signed gen)).hom (PUnit.unit, PUnit.unit) PUnit.unit = 1 := by
  rw [leftUnitor_single, rightUnitor_single]
  decide

/-- In the symmetric group on three letters with the trivial cocycle, over the rational
numbers, the tensor products of `δ_{(0 1)}` and `δ_{(1 2)}` in the two orders are not
isomorphic. -/
theorem not_iso_tensor_swap_perm :
    IsEmpty
      (single ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ) (Equiv.swap 0 1) ⊗
          single ℚ 1 (Equiv.swap 1 2) ≅
        single ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ) (Equiv.swap 1 2) ⊗
          single ℚ 1 (Equiv.swap 0 1)) :=
  not_iso_tensor_swap ℚ 1 (by decide)

end Explicit

end VecGSanity

end TensorCat
