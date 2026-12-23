import Canon.HigherCat.MoritaGamma.Sanity
import Canon.HigherCat.MoritaGamma.Witnesses.IteratedDelooping
import Canon.Published3.HigherCat.CompositeAlgebraGamma

/-!
# Tests for the `Γ`-object of composite algebras

Its value at `⟨m⟩` is the uple space of composite algebras of the `m`-th power, it is determined
up to isomorphism, and its value-by-value completions are the Morita `Γ`-objects.  For the trivial
symmetric monoidal infinity-category it is the constant `Γ`-object at the point.  For a
commutative monoid `M` its value at `⟨k⟩` has one object, the unit of `M ^ k`, and the bimodules
are the elements of `M ^ k`, composed by the product.
-/

namespace Published3.CompositeAlgebraGammaSanity

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat InfinityCat SymmetricMonoidalSanity

variable {n : ℕ} {V : SSet.{u}} {q : V ⟶ NFin.{u}}
  {Y Y' B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- Property. The value at `⟨m⟩` is the uple space of composite algebras of the `m`-th power. -/
theorem isAlgUple_obj (h : IsCompositeAlgebraGamma q n Y) (m : SegalGamma) :
    IsAlgUple (deltaPower.proj q n m) (Y.obj m) :=
  MoritaGammaSanity.isAlgUple_obj_of_isAlgGamma q h.2.2 m

/-- Property. The `Γ`-object of composite algebras is determined up to isomorphism. -/
theorem iff_nonempty_iso (h : IsCompositeAlgebraGamma q n Y) :
    IsCompositeAlgebraGamma q n Y' ↔ Nonempty (Y' ≅ Y) := by
  refine ⟨fun h' => MoritaGammaSanity.isAlgGamma_nonempty_iso q h'.2.2 h.2.2, ?_⟩
  rintro ⟨e⟩
  obtain ⟨h1, h2, ι, hι⟩ := h
  refine ⟨h1, h2, e.hom ≫ ι, fun m K => ?_⟩
  have := (hι m K).1
  have : IsIso ((e.hom.app m).app (op K)) := ((e.app m).app (op K)).isIso_hom
  refine ⟨?_, ?_⟩
  · change Mono ((e.hom.app m).app (op K) ≫ (ι.app m).app (op K))
    infer_instance
  · change Subcomplex.range ((e.hom.app m).app (op K) ≫ (ι.app m).app (op K)) = _
    rw [Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top, (hι m K).2]

/-- Property. The Morita `Γ`-objects of `q` are the value-by-value completions of the fold Segal
spaces underlying the `Γ`-object of composite algebras. -/
theorem isMoritaGamma_iff :
    IsMoritaGamma q n B ↔
      ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (i : Y ⋙ underlyingSegal (n + 1) ⟶ B),
        IsCompositeAlgebraGamma q n Y ∧ ∀ m, IsCompletion (i.app m) :=
  ⟨fun ⟨h1, h2, Y, i, hY, hi⟩ => ⟨Y, i, ⟨h1, h2, hY⟩, hi⟩,
    fun ⟨Y, i, ⟨h1, h2, hY⟩, hi⟩ => ⟨h1, h2, Y, i, hY, hi⟩⟩

/-- Value. For the identity of `N(Fin_*)`, the trivial symmetric monoidal infinity-category, the
`Γ`-object of composite algebras is the constant `Γ`-object at the point: every power has exactly
one algebra of each shape, with only the identity map. -/
theorem id_iff (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    IsCompositeAlgebraGamma (𝟙 NFin.{u}) n Y ↔
      Nonempty (Y ≅ (Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}))) :=
  iff_nonempty_iso ⟨SymmetricMonoidalSanity.isSymmetricMonoidal_id,
    fun _ r h => hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric_id r h,
    isAlgGamma_id_const_point n⟩

/-- Non-example. For the trivial symmetric monoidal infinity-category neither the empty `Γ`-object
nor the constant one at two points is the `Γ`-object of composite algebras. -/
theorem not_id_const_bot (n : ℕ) :
    ¬ IsCompositeAlgebraGamma (𝟙 NFin.{u}) n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1) ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}))) ∧
    ¬ IsCompositeAlgebraGamma (𝟙 NFin.{u}) n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1) (HigherCat.discrete.obj (ULift.{u} Bool)))) := by
  rw [id_iff, id_iff]
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · let f := (((e.app (0 : ℕ)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)).toEquiv
    exact (f.symm (stdSimplex.obj₀Equiv.symm 0)).2
  · let f := (((e.app (0 : ℕ)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)).toEquiv
    have h : f (ULift.up false) = f (ULift.up true) :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    exact Bool.false_ne_true (congrArg ULift.down (f.injective h))

/-- Non-example. The inclusion of the empty simplicial subset of `N(Fin_*)` is no symmetric
monoidal infinity-category, so it has no `Γ`-object of composite algebras. -/
theorem not_bot (n : ℕ) (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    ¬ IsCompositeAlgebraGamma (⊥ : NFin.{u}.Subcomplex).ι n Y :=
  fun h => not_isSymmetricMonoidal_bot h.1

/-- Example. A commutative monoid `M` is a symmetric monoidal infinity-category without morphisms
other than identities.  Its `Γ`-object `Y` of composite algebras exists for every number `n` of
multiplications.  With at least one multiplication `Y⟨k⟩` has one object, the unit of `M ^ k`.  In
each of the `n` directions, with every other index before the last equal to `[1]`, the edges are
the elements of `M ^ k`, the iterated bimodules, and the composite of two is their product. -/
theorem exists_monoid (M : Type u) [CommMonoid M] (n : ℕ) :
    ∃ Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1),
      IsCompositeAlgebraGamma (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) n Y ∧
      (0 < n → ∀ k : ℕ, Nonempty (Unique (Y.obj k).Obj)) ∧
      ∀ (k : ℕ) (i : Fin n) (K : Fin (n + 1) → SimplexCategory),
        (∀ j : Fin n, j ≠ i → (K j.castSucc).len = 1) →
        ∃ (e₁ : (((Y.obj k).slice i.castSucc K) _⦋1⦌) _⦋0⦌ ≃ (Fin k → M))
          (e₂ : (((Y.obj k).slice i.castSucc K) _⦋2⦌) _⦋0⦌ ≃ (Fin k → M) × (Fin k → M)),
          ∀ t : (((Y.obj k).slice i.castSucc K) _⦋2⦌) _⦋0⦌,
            e₁ ((((Y.obj k).slice i.castSucc K).δ 2).app (op ⦋0⦌) t) = (e₂ t).1 ∧
            e₁ ((((Y.obj k).slice i.castSucc K).δ 0).app (op ⦋0⦌) t) = (e₂ t).2 ∧
            e₁ ((((Y.obj k).slice i.castSucc K).δ 1).app (op ⦋0⦌) t) =
              (e₂ t).1 * (e₂ t).2 :=
  ⟨elementsGamma (monoidFunctor M) n,
    ⟨isSymmetricMonoidal_monoid M, fun D r hr => by
      obtain ⟨t, sq⟩ := id hr
      exact hasGoodRelativeTensorProducts_of_isPullback_elements (monoidFunctor M) sq
        (DeltaOfSymmetricSanity.isDeltaMonoidal (isSymmetricMonoidal_monoid M) hr),
      isAlgGamma_elementsGamma_monoid M n⟩,
    fun hn k => nonempty_unique_obj_elementsGamma_monoid_pos M hn k,
    exists_equiv_slice_elementsGamma_monoid_castSucc M⟩

end Published3.CompositeAlgebraGammaSanity
