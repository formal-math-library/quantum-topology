/-
Tests for universal gradings.
-/
import Canon.TensorCat.UniversalGrading
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.VecG.Grading
import Mathlib.Algebra.Group.Shrink
import Mathlib.Logic.Small.Basic

/-!
# Tests for universal gradings

* Examples: the grading of `Vec_G^ω` by `G` is universal, and the grading by a homomorphism out
  of `G` is universal exactly when the homomorphism is bijective.
* Failures: a non-faithful grading is not universal, even of the category of vector spaces; the
  trivial grading of `Vec_G^ω`, `G` non-trivial, is faithful and not universal.
* Properties: a homomorphism carrying degrees to degrees of a faithful grading is surjective and
  determines its components; the groups in the definition may live in any universe; two universal
  gradings differ by exactly one isomorphism.
-/

namespace TensorCat.UniversalGradingSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w' v u

variable {U : Type w} [Group U] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [MonoidalCategory C]

/-- A universal grading is faithful. -/
theorem isFaithful_of_isUniversal (γ : Grading U C) (hγ : γ.IsUniversal) : γ.IsFaithful := hγ.1

/-- A homomorphism carrying degrees to the degrees of a faithful grading is surjective. -/
theorem surjective_of_compatible (γ : Grading U C) (δ : Grading G C) (hδ : δ.IsFaithful)
    (π : U →* G) (hπ : ∀ (u : U) (X : C), γ.component u X → δ.component (π u) X) :
    Function.Surjective π := by
  intro g
  obtain ⟨X, hX, hX0⟩ := hδ g
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  by_contra hne
  push Not at hne
  apply hX0
  have hι : ∀ i, b.ι i = 0 := fun i => by
    rw [← cancel_mono e.inv, zero_comp]
    exact δ.eq_zero_of_ne (hne (d i)) (hπ _ _ (hY i)) hX _
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) e
  rw [← IsBilimit.total hb]
  simp [hι]

/-- Along such a homomorphism the degree `g` objects of the coarse grading are the direct sums of
objects of the fine degrees over `g`. -/
theorem component_iff_of_compatible (γ : Grading U C) (δ : Grading G C) (π : U →* G)
    (hπ : ∀ (u : U) (X : C), γ.component u X → δ.component (π u) X) (g : G) (X : C) :
    δ.component g X ↔ ∃ (n : ℕ) (d : Fin n → U) (Y : Fin n → C) (b : Bicone Y),
      (∀ i, γ.component (d i) (Y i) ∧ (IsZero (Y i) ∨ π (d i) = g)) ∧ Nonempty b.IsBilimit ∧
        Nonempty (X ≅ b.pt) := by
  constructor
  · intro hX
    obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
    refine ⟨n, d, Y, b, fun i => ⟨hY i, ?_⟩, ⟨hb⟩, ⟨e⟩⟩
    refine or_iff_not_imp_right.2 fun hi => (IsZero.iff_id_eq_zero _).2 ?_
    have h : b.ι i ≫ e.inv = 0 := δ.eq_zero_of_ne hi (hπ _ _ (hY i)) hX _
    rw [← bicone_ι_π_self b i, (cancel_mono e.inv).1 (h.trans zero_comp.symm), zero_comp]
  · rintro ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩
    refine δ.of_iso e.symm (δ.biproduct_mem g b hb fun i => ?_)
    rcases (hY i).2 with h | h
    · exact δ.of_isZero g h
    · exact h ▸ hπ _ _ (hY i).1

/-- Universality is the same with the homomorphism asked to be surjective and unique among the
surjective ones. -/
theorem isUniversal_iff_surjective (γ : Grading U C) :
    γ.IsUniversal ↔ γ.IsFaithful ∧ ∀ (G : Type u) [Group G] (δ : Grading G C), δ.IsFaithful →
      ∃! π : U →* G, Function.Surjective π ∧
        ∀ (u : U) (X : C), γ.component u X → δ.component (π u) X := by
  refine ⟨fun h => ⟨h.1, fun G _ δ hδ => ?_⟩, fun h => ⟨h.1, fun G _ δ hδ => ?_⟩⟩
  · obtain ⟨π, hπ, huniq⟩ := h.2 G δ hδ
    exact ⟨π, ⟨surjective_of_compatible γ δ hδ π hπ, hπ⟩, fun π' h' => huniq π' h'.2⟩
  · obtain ⟨π, hπ, huniq⟩ := h.2 G δ hδ
    exact ⟨π, hπ.2, fun π' h' => huniq π' ⟨surjective_of_compatible γ δ hδ π' h', h'⟩⟩

/-- A group that grades a category faithfully has a copy in the universe of its objects, so a
universal grading factors every faithful grading, by a group in any universe, exactly once. -/
theorem existsUnique_hom_of_isUniversal (γ : Grading U C) (hγ : γ.IsUniversal) (δ : Grading G C)
    (hδ : δ.IsFaithful) :
    ∃! π : U →* G, ∀ (u : U) (X : C), γ.component u X → δ.component (π u) X := by
  choose X hX hX0 using hδ
  have : Small.{u} G := small_of_injective (f := X) fun g h hgh =>
    δ.eq_of_mem_of_mem (hX0 g) (hX g) (hgh ▸ hX h)
  let e : Shrink.{u} G ≃* G := Shrink.mulEquiv
  let δ' : Grading (Shrink.{u} G) C :=
    { component := fun s => δ.component (e s)
      tensor_mem := fun h h' => by rw [map_mul]; exact δ.tensor_mem h h'
      eq_zero_of_ne := fun h => δ.eq_zero_of_ne (e.injective.ne h)
      unit_mem := by rw [map_one]; exact δ.unit_mem
      exists_decomposition := fun A => by
        obtain ⟨n, d, Y, b, hY, hb, i⟩ := δ.exists_decomposition A
        exact ⟨n, fun j => e.symm (d j), Y, b,
          fun j => by rw [e.apply_symm_apply]; exact hY j, hb, i⟩
      biproduct_mem := fun s => δ.biproduct_mem (e s)
      isClosedUnderIsomorphisms := fun s => δ.isClosedUnderIsomorphisms (e s)
      isClosedUnderKernels := fun s => δ.isClosedUnderKernels (e s)
      isClosedUnderCokernels := fun s => δ.isClosedUnderCokernels (e s)
      monoidalPreadditive := δ.monoidalPreadditive }
  obtain ⟨π, hπ, huniq⟩ := hγ.2 _ δ' fun s => ⟨X (e s), hX (e s), hX0 (e s)⟩
  refine ⟨e.toMonoidHom.comp π, hπ, fun π' hπ' => ?_⟩
  have h := huniq (e.symm.toMonoidHom.comp π') fun u A hA => by
    show δ.component (e (e.symm (π' u))) A
    rw [e.apply_symm_apply]
    exact hπ' u A hA
  rw [← h]
  ext u
  exact (e.apply_symm_apply _).symm

/-- Two universal gradings differ by exactly one isomorphism of groups carrying the degree of
each object to its degree. -/
theorem existsUnique_mulEquiv_of_isUniversal (γ : Grading U C) (δ : Grading G C)
    (hγ : γ.IsUniversal) (hδ : δ.IsUniversal) :
    ∃! e : U ≃* G, ∀ (u : U) (X : C), γ.component u X → δ.component (e u) X := by
  obtain ⟨π, hπ, huniq⟩ := existsUnique_hom_of_isUniversal γ hγ δ hδ.1
  obtain ⟨ρ, hρ, -⟩ := existsUnique_hom_of_isUniversal δ hδ γ hγ.1
  have h1 : ∀ u, ρ (π u) = u := fun u => by
    obtain ⟨X, hX, hX0⟩ := hγ.1 u
    exact γ.eq_of_mem_of_mem hX0 (hρ _ _ (hπ _ _ hX)) hX
  have h2 : ∀ g, π (ρ g) = g := fun g => by
    obtain ⟨X, hX, hX0⟩ := hδ.1 g
    exact δ.eq_of_mem_of_mem hX0 (hπ _ _ (hρ _ _ hX)) hX
  exact ⟨{ toFun := π, invFun := ρ, left_inv := h1, right_inv := h2, map_mul' := π.map_mul },
    hπ, fun e he => MulEquiv.ext fun u => DFunLike.congr_fun (huniq e.toMonoidHom he) u⟩

section VecG

variable (k : Type u) [Field k] {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The grading of `Vec_G^ω` by the degrees in `G` is universal. -/
theorem isUniversal_vecG :
    (VecG.gradingOfHom (k := k) (ω := ω) (MonoidHom.id G)).IsUniversal := by
  refine ⟨(VecG.gradingOfHom_isFaithful_iff _).2 fun g => ⟨g, rfl⟩, fun Z _ δ _ => ?_⟩
  refine ⟨VecG.degHom δ, fun g X hX => (VecG.component_iff_degHom δ _ X).2 fun i => by
    rw [← hX i]; rfl, fun π hπ => MonoidHom.ext fun g => ?_⟩
  exact (VecG.degOfGrading_eq δ (hπ g _ (VecG.fibre_single (MonoidHom.id G) g))).symm

/-- In `Vec_G^ω` every grading, faithful or not, is induced from the universal one by exactly
one homomorphism. -/
theorem existsUnique_hom_vecG {Z : Type w} [Group Z] (δ : Grading Z (VecG k ω)) :
    ∃! π : G →* Z, ∀ (g : G) (X : VecG k ω),
      (VecG.gradingOfHom (k := k) (ω := ω) (MonoidHom.id G)).component g X →
        δ.component (π g) X := by
  refine ⟨VecG.degHom δ, fun g X hX => (VecG.component_iff_degHom δ _ X).2 fun i => by
    rw [← hX i]; rfl, fun π hπ => MonoidHom.ext fun g => ?_⟩
  exact (VecG.degOfGrading_eq δ (hπ g _ (VecG.fibre_single (MonoidHom.id G) g))).symm

/-- The grading of `Vec_G^ω` by a homomorphism out of `G` is universal exactly when the
homomorphism is bijective. -/
theorem isUniversal_gradingOfHom_iff {Z : Type w} [Group Z] (φ : G →* Z) :
    (VecG.gradingOfHom (k := k) (ω := ω) φ).IsUniversal ↔ Function.Bijective φ := by
  constructor
  · intro h
    obtain ⟨π, hπ, -⟩ := existsUnique_hom_of_isUniversal _ h _ (isUniversal_vecG k ω).1
    refine ⟨Function.LeftInverse.injective (g := π) fun g => ?_,
      (VecG.gradingOfHom_isFaithful_iff φ).1 h.1⟩
    exact (Grading.eq_of_mem_of_mem _ (VecG.not_isZero_single g)
      (hπ (φ g) _ (VecG.fibre_single φ g)) (VecG.fibre_single (MonoidHom.id G) g))
  · intro hφ
    refine ⟨(VecG.gradingOfHom_isFaithful_iff φ).2 hφ.2, fun H _ δ hδ => ?_⟩
    obtain ⟨π, hπ, huniq⟩ := (isUniversal_vecG k ω).2 H δ hδ
    let e := MulEquiv.ofBijective φ hφ
    refine ⟨π.comp e.symm.toMonoidHom, fun z X hX => hπ _ X fun i => ?_, fun π' hπ' => ?_⟩
    · show X.deg i = e.symm z
      rw [← hX i]
      exact (e.symm_apply_apply _).symm
    · have h := huniq (π'.comp e.toMonoidHom) fun g X hX => hπ' (φ g) X fun i => congrArg φ (hX i)
      rw [← h]
      ext z
      exact congrArg π' (e.apply_symm_apply z).symm

/-- For a non-trivial group `G`, the grading of `Vec_G^ω` by the trivial group is faithful and
not universal. -/
theorem not_isUniversal_trivial_vecG [Nontrivial G] :
    (VecG.gradingOfHom (k := k) (ω := ω) (1 : G →* PUnit.{1})).IsFaithful ∧
      ¬ (VecG.gradingOfHom (k := k) (ω := ω) (1 : G →* PUnit.{1})).IsUniversal := by
  refine ⟨(VecG.gradingOfHom_isFaithful_iff _).2 fun _ => ⟨1, rfl⟩, fun h => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  exact hab (((isUniversal_gradingOfHom_iff k ω _).1 h).1 rfl)

/-- A grading that is not faithful is not universal, even when the trivial group alone grades the
category faithfully: the vector spaces, here `Vec_G^ω` for the trivial group, graded by any
non-trivial group. -/
theorem not_isUniversal_of_not_surjective [Subsingleton G] {Z : Type w} [Group Z] [Nontrivial Z] :
    ¬ (VecG.gradingOfHom (k := k) (ω := ω) (1 : G →* Z)).IsUniversal := fun h => by
  obtain ⟨z, hz⟩ := exists_ne (1 : Z)
  obtain ⟨g, hg⟩ := (VecG.gradingOfHom_isFaithful_iff _).1 h.1 z
  exact hz hg.symm

/-- The grading of `Vec_G^ω` by the inverse degrees in a commutative group is universal too, so a
universal grading is unique only up to an isomorphism of groups. -/
theorem isUniversal_inverse_degrees {A : Type v} [CommGroup A]
    (ω : groupCohomology.mulCocycles₃ A kˣ) :
    (VecG.gradingOfHom (k := k) (ω := ω) (MulEquiv.inv A).toMonoidHom).IsUniversal :=
  (isUniversal_gradingOfHom_iff k ω _).2 (MulEquiv.inv A).bijective

end VecG

end TensorCat.UniversalGradingSanity
