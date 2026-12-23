/-
Tests for the left unitor of the composition of centered bimodule categories.
-/
import Canon.Lemmas.BraidedDualizability.UnitBimodComposite
import Canon.Lemmas.Links3.PrTensor.SwappedUnit
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Published3.PrTensor.LeftUnitor

/-!
# Tests for `Canon.Published3.PrTensor.LeftUnitor`

* The left action of `C` on `M` is the left unitor (`isLeftUnitor_ofLeftAction`): so it always
  exists.
* Two left unitors of `M` have isomorphic balanced functors (`IsLeftUnitor.nonempty_iso`), so the
  left unitor is unique up to isomorphism.
* The functor `m ↦ 𝟙 ⊠ m` of the left unitor is the identity (`IsLeftUnitor.nonempty_iso_id`).
* On the pairs of vector spaces the left action followed by the exchange of the two entries presents
  the composite of the regular centered bimodule and the pairs, and is not the left unitor
  (`not_isLeftUnitor_swappedUnit`).
-/

namespace Published3

open CategoryTheory MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B} {M : CenteredBimod C D}

/-- The left action presents the left unitor. -/
theorem isLeftUnitor_ofLeftAction (M : CenteredBimod C D) :
    IsLeftUnitor (CenteredBimod.Composite.ofLeftAction M) :=
  BraidedDualizability.isLeftUnitBimodComposite_ofLeftAction M.toBimodCatB

/-- The universal functor of a left unitor is, as a balanced functor, isomorphic to the left
action. -/
theorem IsLeftUnitor.nonempty_iso_leftAction
    {l : CenteredBimod.Composite (CenteredBimod.regular C) M M} (h : IsLeftUnitor l) :
    Nonempty (l.toComposite.functor ≅
      (BimodCatB.Composite.ofLeftAction M.toBimodCatB).functor) := by
  obtain ⟨e, hn, hb, -, -⟩ := h
  let F := l.toComposite.functor.functor
  have hr : ∀ (c : C.carrier) {m m' : M.carrier} (g : m ⟶ m'),
      (F.obj c).map g ≫ (e c m').hom = (e c m).hom ≫ (c ⊴ₗ g) := fun c m m' g => by
    have h := hn (𝟙 c) g
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      MonoidalLeftAction.id_actionHom] at h
    exact h
  have hl : ∀ {c c' : C.carrier} (f : c ⟶ c') (m : M.carrier),
      (F.map f).app m ≫ (e c' m).hom = (e c m).hom ≫ (f ⊵ₗ m) := fun {c c'} f m => by
    have h := hn f (𝟙 m)
    rw [CategoryTheory.Functor.map_id, Category.id_comp, MonoidalLeftAction.actionHom_id] at h
    exact h
  exact ⟨BalancedFunctor.isoMk
    (NatIso.ofComponents (fun c => NatIso.ofComponents (e c) (hr c))
      fun f => NatTrans.ext (funext (hl f))) hb⟩

/-- The universal functors of two left unitors are isomorphic as balanced functors. -/
theorem IsLeftUnitor.nonempty_iso
    {l l' : CenteredBimod.Composite (CenteredBimod.regular C) M M} (h : IsLeftUnitor l)
    (h' : IsLeftUnitor l') : Nonempty (l.toComposite.functor ≅ l'.toComposite.functor) := by
  obtain ⟨e⟩ := h.nonempty_iso_leftAction
  obtain ⟨e'⟩ := h'.nonempty_iso_leftAction
  exact ⟨e ≪≫ e'.symm⟩

/-- The functor `m ↦ 𝟙 ⊠ m` of a left unitor is isomorphic to the identity functor. -/
theorem IsLeftUnitor.nonempty_iso_id
    {l : CenteredBimod.Composite (CenteredBimod.regular C) M M} (h : IsLeftUnitor l) :
    Nonempty (l.toComposite.functor.functor.obj (𝟙_ C.carrier) ≅ 𝟭 M.carrier) := by
  obtain ⟨e⟩ := h.nonempty_iso_leftAction
  exact ⟨(BalancedFunctor.functorIso e).app (𝟙_ C.carrier) ≪≫
    NatIso.ofComponents (fun m => λₗ m) fun g =>
      (MonoidalLeftAction.actionUnitIso_hom_naturality g).symm⟩

/-- On the pairs of vector spaces the left action followed by the exchange of the two entries is not
the left unitor. -/
theorem not_isLeftUnitor_swappedUnit (k : Type u) [Field k] : ¬ IsLeftUnitor (swappedUnit k) :=
  not_isLeftUnitBimodComposite_swappedUnit k

end Published3
