/-
Tests for the embedding of the Drinfeld centre of a factor in that of a Deligne product.
-/
import Canon.Lemmas.Checks.RightExactFunctoriality
import Canon.Published2.DeligneCentre

/-!
# Tests for the centre of a factor in the centre of a Deligne product

* The half-braiding of `X ⊠ 𝟙` is the only one with its values at the objects `U ⊠ V`.
* The embedding has the monoidal structure of `C ⊠ D`, and it is full and faithful when the unit
  object of `D` has only scalar endomorphisms.
* In the product of `C` with the vector spaces it is isomorphic to the identity, as a braided
  monoidal functor.
-/

namespace Published2.DeligneCentre.Sanity

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe w v u

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, v, u} k}
  (T : FinTensorCat.Product C D E)

/-- Value. The half-braiding of `X ⊠ 𝟙` at `U ⊠ V`. -/
theorem halfBraiding_apply (X : DrinfeldCenter C.carrier) (p : C.carrier × D.carrier) :
    ((halfBraiding T X).β (T.functor.obj p)).hom =
      μ T.functor ((DrinfeldCenter.forget _).obj X, 𝟙_ D.carrier) p ≫
        T.functor.map (Prod.mkHom (X.halfBraiding p.1).hom ((λ_ p.2).hom ≫ (ρ_ p.2).inv)) ≫
          δ T.functor p ((DrinfeldCenter.forget _).obj X, 𝟙_ D.carrier) := by
  unfold halfBraiding
  generalize_proofs h
  exact h.choose_spec p.1 p.2

/-- Uniqueness. The half-braiding of `X ⊠ 𝟙` is the only one with these values. -/
theorem eq_halfBraiding {X : DrinfeldCenter C.carrier}
    {b : HalfBraiding (T.functor.obj ((DrinfeldCenter.forget _).obj X, 𝟙_ D.carrier))}
    (hb : ∀ p, (b.β (T.functor.obj p)).hom =
      μ T.functor ((DrinfeldCenter.forget _).obj X, 𝟙_ D.carrier) p ≫
        T.functor.map (Prod.mkHom (X.halfBraiding p.1).hom ((λ_ p.2).hom ≫ (ρ_ p.2).inv)) ≫
          δ T.functor p ((DrinfeldCenter.forget _).obj X, 𝟙_ D.carrier)) :
    b = halfBraiding T X :=
  halfBraiding_ext T fun p => (hb p).trans (halfBraiding_apply T X p).symm

/-- Value. The embedding has the unit morphism of `C ⊠ D`. -/
theorem forget_map_ε : (DrinfeldCenter.forget _).map (ε (embedding T).toFunctor) = ε T.functor := by
  have h : ε ((DrinfeldCenter.forget C.carrier).prod'
      (𝟙_ (DrinfeldCenter C.carrier ⥤ D.carrier))) = 𝟙 _ :=
    Prod.ext (Functor.prod'_ε_fst _ _) (Functor.prod'_ε_snd _ _)
  exact (congrArg (ε T.functor ≫ T.functor.map ·) h).trans
    ((congrArg (ε T.functor ≫ ·) (T.functor.map_id _)).trans (Category.comp_id _))

/-- Value. The embedding has the tensor structure of `C ⊠ D`. -/
theorem forget_map_μ (X Y : DrinfeldCenter C.carrier) :
    (DrinfeldCenter.forget _).map (μ (embedding T).toFunctor X Y) =
      μ T.functor ((DrinfeldCenter.forget _).obj X, 𝟙_ _) ((DrinfeldCenter.forget _).obj Y, 𝟙_ _) ≫
        T.functor.map (Prod.mkHom (𝟙 _) (λ_ _).hom) := by
  refine congrArg (μ T.functor _ _ ≫ ·) (congrArg T.functor.map ?_)
  exact Prod.ext (Functor.prod'_μ_fst _ _ _ _) (Functor.prod'_μ_snd _ _ _ _)

/-- Property. The embedding is full and faithful when the unit object of `D` has only scalar
endomorphisms. -/
theorem full_and_faithful {C D E : FinTensorCat.{w, v, v + 1} k} (T : FinTensorCat.Product C D E)
    (h0 : ¬ Limits.IsZero (𝟙_ D.carrier))
    (hD : ∀ g : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier, ∃ c : k, g = c • 𝟙 _) :
    (embedding T).toFunctor.Full ∧ (embedding T).toFunctor.Faithful := by
  have hT := T.isDeligneTensorProduct
  have hf (n : D.carrier) (hn : ¬ Limits.IsZero n) {m m' : C.carrier} {f g : m ⟶ m'}
      (h : T.functor.map (Prod.mkHom f (𝟙 n)) = T.functor.map (Prod.mkHom g (𝟙 n))) : f = g :=
    (Checks.RightExactFunctoriality.faithful_flip_obj hT hn).map_injective h
  have hs {m m' : C.carrier} (g : T.functor.obj (m, 𝟙_ _) ⟶ T.functor.obj (m', 𝟙_ _)) :
      ∃ f, T.functor.map (Prod.mkHom f (𝟙 (𝟙_ D.carrier))) = g := by
    obtain ⟨e, he⟩ := hT.exists_linearEquiv_hom m m' (𝟙_ D.carrier) (𝟙_ D.carrier)
    have h (z : (m ⟶ m') ⊗[k] (𝟙_ D.carrier ⟶ 𝟙_ D.carrier)) : ∃ f, f ⊗ₜ 𝟙 _ = z := by
      induction z with
      | zero => exact ⟨0, TensorProduct.zero_tmul _ _⟩
      | tmul f g =>
        obtain ⟨c, rfl⟩ := hD g
        exact ⟨c • f, TensorProduct.smul_tmul _ _ _⟩
      | add x y hx hy =>
        obtain ⟨⟨f, rfl⟩, f', rfl⟩ := hx, hy
        exact ⟨f + f', TensorProduct.add_tmul _ _ _⟩
    obtain ⟨f, hf⟩ := h (e.symm g)
    refine ⟨f, Eq.trans ?_ ((congrArg e hf).trans (e.apply_symm_apply g))⟩
    rw [he, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  refine ⟨⟨fun {X Y} g => ?_⟩, ⟨fun {X Y} f g h => DrinfeldCenter.hom_ext
    (hf _ h0 (congrArg (DrinfeldCenter.forget _).map h))⟩⟩
  obtain ⟨f, hfg⟩ := hs ((DrinfeldCenter.forget _).map g)
  refine ⟨DrinfeldCenter.homMk f fun U => ?_, DrinfeldCenter.hom_ext hfg⟩
  have h1 : T.functor.map (Prod.mkHom f (𝟙 (𝟙_ D.carrier))) ▷ T.functor.obj (U, 𝟙_ _) ≫
        ((halfBraiding T Y).β (T.functor.obj (U, 𝟙_ _))).hom =
      ((halfBraiding T X).β (T.functor.obj (U, 𝟙_ _))).hom ≫
        T.functor.obj (U, 𝟙_ _) ◁ T.functor.map (Prod.mkHom f (𝟙 (𝟙_ D.carrier))) := by
    rw [hfg]
    exact DrinfeldCenter.halfBraiding_comm g (T.functor.obj (U, 𝟙_ _))
  rw [halfBraiding_apply, halfBraiding_apply, μ_natural_left_assoc, ← Functor.map_comp_assoc,
    Category.assoc, Category.assoc, δ_natural_right, ← Functor.map_comp_assoc,
    cancel_epi, cancel_mono] at h1
  have h2 : (λ_ (𝟙_ D.carrier)).hom ≫ (ρ_ (𝟙_ D.carrier)).inv = 𝟙 _ := by simp [unitors_equal]
  rw [h2] at h1
  refine hf (𝟙_ _ ⊗ 𝟙_ _) (fun h => h0 (h.of_iso (λ_ _).symm)) (Eq.trans ?_ (h1.trans ?_))
  · exact congrArg T.functor.map (Prod.ext rfl (by simp))
  · exact congrArg T.functor.map (Prod.ext rfl (by simp))

/-- Example. In the product of `C` with the finite-dimensional vector spaces, which is `C`, the
embedding of the centre is isomorphic to the identity, as a braided monoidal functor. -/
theorem nonempty_embedding_iso {C : FinTensorCat.{w, w, w + 1} k}
    {T : FinTensorCat.Product C (FinTensorCat.vect k) C} (hT : T.IsRightUnit) :
    Nonempty (embedding T ≅ { toFunctor := 𝟭 (DrinfeldCenter C.carrier) }) := by
  obtain ⟨ψ, h1, h2, h3⟩ := hT
  have h (X : DrinfeldCenter C.carrier) (U : C.carrier) :
      (ψ ((DrinfeldCenter.forget _).obj X)).hom ▷ U ≫ (X.halfBraiding U).hom =
        ((halfBraiding T X).β U).hom ≫ U ◁ (ψ ((DrinfeldCenter.forget _).obj X)).hom := by
    have h4 : ((halfBraiding T X).β (T.functor.obj (U, 𝟙_ _))).hom ≫
        ((ψ U).hom ⊗ₘ (ψ ((DrinfeldCenter.forget _).obj X)).hom) =
          ((ψ ((DrinfeldCenter.forget _).obj X)).hom ⊗ₘ (ψ U).hom) ≫ (X.halfBraiding U).hom := by
      rw [halfBraiding_apply, ← h2, ← h2]
      simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
      rw [← h1, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      congr 3
      exact Prod.ext (by simp) (by simp [unitors_equal])
    rw [← cancel_epi (_ ◁ (ψ U).hom), ← tensorHom_def'_assoc, ← h4, tensorHom_def,
      ← HalfBraiding.naturality_assoc]
  let f (X : DrinfeldCenter C.carrier) : (embedding T).obj X ⟶ X :=
    DrinfeldCenter.homMk (X := (embedding T).obj X) (ψ ((DrinfeldCenter.forget _).obj X)).hom (h X)
  have (X : DrinfeldCenter C.carrier) : IsIso (f X) := by
    have : IsIso ((DrinfeldCenter.forget _).map (f X)) :=
      inferInstanceAs (IsIso (ψ ((DrinfeldCenter.forget _).obj X)).hom)
    exact isIso_of_reflects_iso _ (DrinfeldCenter.forget _)
  let e : (embedding T).toFunctor ≅ 𝟭 _ := NatIso.ofComponents
    (fun X => @asIso _ _ _ _ (f X) (this X)) fun g => DrinfeldCenter.hom_ext (h1 _)
  have : NatTrans.IsMonoidal e.hom :=
    { unit := DrinfeldCenter.hom_ext ((congrArg (· ≫ _) (forget_map_ε T)).trans h3)
      tensor := fun X Y => DrinfeldCenter.hom_ext <| by
        have h5 := h2 ((DrinfeldCenter.forget _).obj X) ((DrinfeldCenter.forget _).obj Y)
        refine ((congrArg (· ≫ _) (forget_map_μ T X Y)).trans (Category.assoc _ _ _)).trans ?_
        exact h5.trans (Category.comp_id _).symm }
  exact ⟨⟨⟨e.hom, inferInstance⟩, ⟨e.inv, inferInstance⟩, BraidedFunctor.Hom.ext e.hom_inv_id,
    BraidedFunctor.Hom.ext e.inv_hom_id⟩⟩

end Published2.DeligneCentre.Sanity
