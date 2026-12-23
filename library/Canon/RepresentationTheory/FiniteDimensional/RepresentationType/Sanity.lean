import Canon.RepresentationTheory.FiniteDimensional.RepresentationType

namespace RepresentationTypeQtSanity

open Skein

/-- Genus two: `E = {g - 1, …, 3g - 3} = {1, 3}`.
Catalogue: qt-not-index-set-e. -/
theorem verlindeExponents_two : verlindeExponents 2 = {1, 3} := by
  decide

/-- Genus zero: the index set is empty (the range `j = 0, …, g - 1` is empty).
Catalogue: qt-not-index-set-e. -/
theorem verlindeExponents_zero : verlindeExponents 0 = ∅ := by
  decide

/-- `E` has exactly `g` elements, one for each `j = 0, …, g - 1`.
Catalogue: qt-not-index-set-e. -/
theorem card_verlindeExponents (g : ℕ) : (verlindeExponents g).card = g := by
  unfold verlindeExponents
  rw [Finset.card_image_of_injective _ (fun a b h => by omega),
    Finset.card_range]

/-- For `g ≥ 1`, `j ∈ E` iff `g - 1 ≤ j ≤ 3g - 3` and `j` has the parity of `g - 1`.
Catalogue: qt-not-index-set-e. -/
theorem mem_verlindeExponents_iff {g : ℕ} (hg : 1 ≤ g) (j : ℕ) :
    j ∈ verlindeExponents g ↔ g - 1 ≤ j ∧ j ≤ 3 * g - 3 ∧ Even (j - (g - 1)) := by
  simp only [verlindeExponents, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by omega, by omega, ⟨t, by omega⟩⟩
  · rintro ⟨h₁, h₂, r, hr⟩
    exact ⟨r, by omega, by omega⟩

section Agreement

universe u

open CategoryTheory ModuleCat

/-- Agreement of `Algebra.IsRepresentationFinite` with Korinman's Definition 5.2 (1): a finite
dimensional `k`-algebra `A` is of finite representation type iff its finite dimensional
indecomposable modules fall into finitely many isomorphism classes.
Catalogue: qt-def-representation-type-finite-tame-wild. -/
theorem isRepresentationFinite_iff_finite_isoClasses (k : Type u) {A : Type u} [Field k]
    [Ring A] [Algebra k A] [FiniteDimensional k A] :
    Algebra.IsRepresentationFinite A ↔
      Finite (Quotient (Setoid.comap Subtype.val (isIsomorphicSetoid (ModuleCat.{u} A)) :
        Setoid {M : ModuleCat.{u} A // FiniteDimensional k M ∧ Indecomposable M})) := by
  constructor
  · rintro ⟨n, M, hM⟩
    have key : ∀ q : Quotient (Setoid.comap Subtype.val (isIsomorphicSetoid (ModuleCat.{u} A)) :
        Setoid {M : ModuleCat.{u} A // FiniteDimensional k M ∧ Indecomposable M}),
        ∃ i, Nonempty (q.out.1 ≅ M i) := fun q =>
      haveI : FiniteDimensional k q.out.1 := q.out.2.1
      hM q.out.1 (Module.Finite.of_restrictScalars_finite k A q.out.1) q.out.2.2
    choose g hg using key
    refine Finite.of_injective g fun q q' h => ?_
    obtain ⟨e⟩ := hg q
    obtain ⟨e'⟩ := hg q'
    rw [h] at e
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound ⟨e ≪≫ e'.symm⟩
  · intro hfin
    let e := Finite.equivFin (Quotient (Setoid.comap Subtype.val
      (isIsomorphicSetoid (ModuleCat.{u} A)) :
        Setoid {M : ModuleCat.{u} A // FiniteDimensional k M ∧ Indecomposable M}))
    refine ⟨_, fun i => (e.symm i).out.1, fun N hN hind => ?_⟩
    have hfd : FiniteDimensional k N := Module.Finite.trans A N
    refine ⟨e ⟦⟨N, hfd, hind⟩⟧, ?_⟩
    dsimp only
    rw [Equiv.symm_apply_apply]
    obtain ⟨f⟩ := Quotient.mk_out (s := Setoid.comap Subtype.val
      (isIsomorphicSetoid (ModuleCat.{u} A))) (⟨N, hfd, hind⟩ :
        {M : ModuleCat.{u} A // FiniteDimensional k M ∧ Indecomposable M})
    exact ⟨f.symm⟩

end Agreement

end RepresentationTypeQtSanity
