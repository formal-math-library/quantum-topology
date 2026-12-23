/-
Tests for the grading of the category of graded vector spaces by a homomorphism.
-/
import Canon.Published.VecG.GradingOfHom
import Canon.TensorCat.TrivialComponent
import Canon.TensorCat.UniversalGrading
import Mathlib.GroupTheory.Perm.Sign

/-!
# Tests for the grading of `Vec_G^ω` by a homomorphism

* Values: the line `δ_g` has degree `φ g`, and no other; the trivial homomorphism puts every
  object in degree `1`; the component of degree `1` consists of the objects supported on the
  kernel.
* The grading is faithful exactly when the homomorphism is surjective.
* Functoriality: an object of degree `z` for `φ` has degree `ψ z` for `ψ ∘ φ`.
* Over a field every grading of `Vec_G^ω` by `Z` belongs to exactly one homomorphism from `G` to
  `Z`, and the grading by `G` itself is universal.
* Example: the sign of a permutation grades the graded vector spaces of the permutations of three
  letters; an even and an odd line together are not homogeneous.
-/

namespace Published.VecG.GradingOfHomSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.VecG

universe u v w w'

section Ring

variable {k : Type u} [CommRing k] [Nontrivial k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {Z : Type w} [Group Z] {W : Type w'} [Group W]

/-- The line `δ_g` has degree `φ g` and no other. -/
theorem component_single_iff (φ : G →* Z) (z : Z) (g : G) :
    (gradingOfHom φ).component z (single k ω g) ↔ φ g = z :=
  ⟨fun h => h PUnit.unit, fun h _ => h⟩

/-- The grading is faithful exactly when the homomorphism is surjective. -/
theorem isFaithful_gradingOfHom_iff (φ : G →* Z) :
    (gradingOfHom φ : Grading Z (VecG k ω)).IsFaithful ↔ Function.Surjective φ := by
  constructor
  · intro h z
    obtain ⟨X, hX, hX0⟩ := h z
    have hne : Nonempty X.ι := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      exact hX0 ((IsZero.iff_id_eq_zero X).2 (hom_ext fun i => isEmptyElim i))
    obtain ⟨i⟩ := hne
    exact ⟨X.deg i, hX i⟩
  · intro h z
    obtain ⟨g, rfl⟩ := h z
    exact ⟨single k ω g, fun _ => rfl, fun h0 =>
      id_single_ne_zero g ((IsZero.iff_id_eq_zero _).1 h0)⟩

/-- The trivial homomorphism puts every object in degree `1`. -/
theorem component_one_gradingOfHom_one :
    (gradingOfHom (1 : G →* Z) : Grading Z (VecG k ω)).component 1 = ⊤ :=
  funext fun _ => eq_true fun _ => rfl

/-- The trivial component consists of the graded vector spaces supported on the kernel. -/
theorem trivialComponent_gradingOfHom (φ : G →* Z) :
    (gradingOfHom φ : Grading Z (VecG k ω)).trivialComponent = supportedOn (φ.ker : Set G) :=
  rfl

/-- The gradings depend functorially on the group: what has degree `z` for `φ` has degree `ψ z`
for the composite `ψ ∘ φ`. -/
theorem component_comp (φ : G →* Z) (ψ : Z →* W) {z : Z} {X : VecG k ω}
    (hX : (gradingOfHom φ).component z X) : (gradingOfHom (ψ.comp φ)).component (ψ z) X :=
  fun i => congrArg ψ (hX i)

/-- For the identity of `G` the objects of degree `g` are the finite direct sums of copies of the
line `δ_g`. -/
theorem component_id_iff (g : G) (X : VecG k ω) :
    (gradingOfHom (MonoidHom.id G)).component g X ↔
      ∃ (n : ℕ) (b : Bicone fun _ : Fin n => single k ω g), Nonempty b.IsBilimit ∧
        Nonempty (X ≅ b.pt) := by
  constructor
  · intro h
    have h1 : ∀ i, X.deg i = g := h
    have h2 : (fun i : X.ι => single k ω (X.deg i)) = fun _ => single k ω g :=
      funext fun i => by rw [h1 i]
    obtain ⟨b, hb⟩ : ∃ b : Bicone fun _ : X.ι => single k ω g, Nonempty b.IsBilimit ∧
        b.pt = X := h2 ▸ ⟨decompBicone X, ⟨decompIsBilimit X⟩, rfl⟩
    exact ⟨Fintype.card X.ι, b.whisker (Fintype.equivFin X.ι).symm,
      ⟨(Bicone.whiskerIsBilimitIff b (Fintype.equivFin X.ι).symm).2 hb.1.some⟩,
      ⟨eqToIso hb.2.symm⟩⟩
  · rintro ⟨n, b, ⟨hb⟩, ⟨e⟩⟩
    have h1 := (gradingOfHom (MonoidHom.id G)).biproduct_mem g b hb fun _ _ => rfl
    exact ((gradingOfHom (MonoidHom.id G)).isClosedUnderIsomorphisms g).of_iso e.symm h1

end Ring

section Field

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {Z : Type w} [Group Z]

/-- A simple object of a graded category is homogeneous. -/
theorem exists_component_of_simple {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] (γ : Grading Z C) (X : C) [Simple X] : ∃ z, γ.component z X := by
  classical
  obtain ⟨n, z, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  have h1 : ∃ i, b.ι i ≠ 0 := by
    by_contra! h
    apply id_nonzero X
    rw [← cancel_epi e.inv, ← cancel_mono e.hom, Category.comp_id, e.inv_hom_id,
      ← IsBilimit.total hb]
    simp [h]
  obtain ⟨i, hi⟩ := h1
  have h2 : Mono (b.ι i) := mono_of_mono_fac (bicone_ι_π_self b i)
  have h3 : Mono (b.ι i ≫ e.inv) := mono_comp _ _
  have h4 : IsIso (b.ι i ≫ e.inv) := (Simple.mono_isIso_iff_nonzero _).2 fun h => hi <| by
    rw [← cancel_mono e.inv, h, zero_comp]
  exact ⟨z i, (γ.isClosedUnderIsomorphisms _).of_iso (asIso (b.ι i ≫ e.inv)) (hY i)⟩

/-- Two gradings with the same components are equal. -/
theorem grading_ext {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    {γ δ : Grading Z C} (h : γ.component = δ.component) : γ = δ := by
  cases γ
  cases δ
  cases h
  rfl

/-- Every grading of `Vec_G^ω` by a group `Z` belongs to exactly one homomorphism from `G`
to `Z`. -/
theorem existsUnique_eq_gradingOfHom (γ : Grading Z (VecG k ω)) :
    ∃! φ : G →* Z, γ = gradingOfHom φ := by
  have huniq : ∀ {z w : Z} {g : G}, γ.component z (single k ω g) →
      γ.component w (single k ω g) → z = w := fun {z w g} hz hw => by
    by_contra hzw
    exact id_single_ne_zero g (γ.eq_zero_of_ne hzw hz hw (𝟙 (single k ω g)))
  choose d hd using fun g : G => exists_component_of_simple γ (single k ω g)
  let φ : G →* Z :=
    { toFun := d
      map_one' := huniq (hd 1) γ.unit_mem
      map_mul' := fun g h => huniq (hd (g * h)) <|
        (γ.isClosedUnderIsomorphisms _).of_iso (X := single k ω g ⊗ single k ω h)
          (monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) fun _ => 1)
          (γ.tensor_mem (hd g) (hd h)) }
  have hφ : γ = gradingOfHom φ := grading_ext <| funext fun z => funext fun X => propext <| by
    constructor
    · intro hX i
      by_contra hi
      have h1 : incl X i = 0 := γ.eq_zero_of_ne hi (hd _) hX _
      exact id_single_ne_zero (X.deg i) (by rw [← incl_proj, h1, zero_comp])
    · intro hX
      refine γ.biproduct_mem z ((decompBicone X).whisker (Fintype.equivFin X.ι).symm)
        ((Bicone.whiskerIsBilimitIff (decompBicone X) (Fintype.equivFin X.ι).symm).2
          (decompIsBilimit X)) fun t => ?_
      exact (hX ((Fintype.equivFin X.ι).symm t) : d _ = z) ▸ hd _
  refine ⟨φ, hφ, fun ψ hψ => MonoidHom.ext fun g => ?_⟩
  have h1 : γ.component (ψ g) (single k ω g) := by
    rw [hψ]
    exact fun _ => rfl
  exact huniq h1 (hd g)

/-- The grading of `Vec_G^ω` by `G` is the universal one: `G` is the universal grading group. -/
theorem isUniversal_gradingOfHom_id :
    (gradingOfHom (MonoidHom.id G) : Grading G (VecG k ω)).IsUniversal := by
  refine ⟨(isFaithful_gradingOfHom_iff _).2 Function.surjective_id, fun H _ δ _ => ?_⟩
  obtain ⟨φ, rfl, -⟩ := existsUnique_eq_gradingOfHom δ
  refine ⟨φ, fun g X hX i => congrArg φ (hX i), fun π hπ => MonoidHom.ext fun g => ?_⟩
  exact ((component_single_iff φ _ g).1 (hπ g (single k ω g) fun _ => rfl)).symm

end Field

/-- The grading of the rational graded vector spaces of the permutations of three letters by the
sign of a permutation. -/
def signGrading : Grading ℤˣ (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)) :=
  gradingOfHom Equiv.Perm.sign

/-- The line of a transposition is odd, the line of a cycle of length three is even, and their sum
is not homogeneous. -/
theorem signGrading_values :
    signGrading.component (-1) (single ℚ 1 (Equiv.swap 0 1)) ∧
      signGrading.component 1 (single ℚ 1 (finRotate 3)) ∧
      ∀ z, ¬ signGrading.component z
        (Obj.of ℚ 1 Bool fun b => if b then Equiv.swap 0 1 else finRotate 3) := by
  have h : Equiv.Perm.sign (finRotate 3) = 1 := by decide
  refine ⟨fun _ => Equiv.Perm.sign_swap (by decide), fun _ => h, fun z hz => ?_⟩
  have h1 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = z := hz true
  have h2 : Equiv.Perm.sign (finRotate 3) = z := hz false
  exact absurd (h1.trans h2.symm) (by decide)

end Published.VecG.GradingOfHomSanity
