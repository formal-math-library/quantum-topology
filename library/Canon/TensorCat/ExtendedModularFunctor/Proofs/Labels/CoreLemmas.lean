/-
Consequences of the laws of a modular functor on simple labels.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Glue

/-!
# Consequences of the laws on simple labels

The forms in which the laws of `LabelCore` are used for arbitrary labels: compatibility with
equal labellings and the laws of disjoint unions read through the inverse isomorphisms.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface
open scoped TensorProduct DirectSum

noncomputable section

namespace BordismPresentation.ModularFunctor

namespace LabelCore

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ} (core : LabelCore θ r)

/-- The gluing maps respect equal labellings and equal classes. -/
theorem glue_congr {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    {l l' : T.index → SimpleClass C} (h : l = l') {p p' q q' : SimpleClass C} (hp : p = p')
    (hq : q = q') (c : q.out ⊗ p.out ⟶ 𝟙_ C) (c' : q'.out ⊗ p'.out ⟶ 𝟙_ C)
    (hc : (eqToHom (congrArg SimpleClass.out hq) ⊗ₘ eqToHom (congrArg SimpleClass.out hp)) ≫ c' =
      c)
    (hl : glueLab G p q l = glueLab G p' q' l') (x : core.space S (glueLab G p q l)) :
    core.glue G l' p' q' c' (congrLab (core.space S) hl x) =
      congrLab (core.space T) h (core.glue G l p q c x) := by
  subst h hp hq
  simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp] at hc
  subst hc
  rfl

/-- The inverse isomorphisms of disjoint unions respect equal labellings. -/
theorem unionIso_symm_congr {S T X : ParametrizedSurface} (P : Union S T X)
    {l l' : S.index → SimpleClass C} {m m' : T.index → SimpleClass C} (hl : l = l') (hm : m = m')
    (h : unionLab P l m = unionLab P l' m') (x : core.space S l) (y : core.space T m) :
    congrLab (core.space X) h ((core.unionIso P l m).symm (x ⊗ₜ y)) =
      (core.unionIso P l' m').symm
        (congrLab (core.space S) hl x ⊗ₜ congrLab (core.space T) hm y) := by
  subst hl hm
  rfl

/-- Disjoint unions of morphisms, on inverse isomorphisms. -/
theorem unionIso_map_symm {S T X S' T' X' : ParametrizedSurface} (P : Union S T X)
    (P' : Union S' T' X') (f : Morphism S S') (g : Morphism T T') (k : Morphism X X')
    (hf : S.surface.carrier ≃ₜ S'.surface.carrier) (hg : T.surface.carrier ≃ₜ T'.surface.carrier)
    (hk : X.surface.carrier ≃ₜ X'.surface.carrier)
    (h1 : f.IsRepresentedBy hf) (h2 : g.IsRepresentedBy hg) (h3 : k.IsRepresentedBy hk)
    (h4 : ∀ x, P'.homeo (hk x) = Sum.map hf hg (P.homeo x))
    (h5 : ∀ i, P'.indexEquiv (k.perm i) = Sum.map f.perm g.perm (P.indexEquiv i))
    (h6 : k.weight = f.weight + g.weight) (l : S'.index → SimpleClass C)
    (m : T'.index → SimpleClass C)
    (hl : unionLab P (fun i => l (f.perm i)) (fun i => m (g.perm i)) =
      fun i => unionLab P' l m (k.perm i))
    (x : core.space S fun i => l (f.perm i)) (y : core.space T fun i => m (g.perm i)) :
    core.map k _ (congrLab (core.space X) hl ((core.unionIso P _ _).symm (x ⊗ₜ y))) =
      (core.unionIso P' l m).symm (core.map f l x ⊗ₜ core.map g m y) := by
  refine (core.unionIso P' l m).injective ?_
  rw [core.unionIso_map P P' f g k hf hg hk h1 h2 h3 h4 h5 h6 l m hl,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
  rfl

/-- Associativity of disjoint unions, on inverse isomorphisms. -/
theorem unionIso_assoc_symm {A B D X Y Z : ParametrizedSurface} (PX : Union A B X)
    (PXD : Union X D Z) (PY : Union B D Y) (PAY : Union A Y Z)
    (h1 : ∀ z, Equiv.sumAssoc A.surface.carrier B.surface.carrier D.surface.carrier
      (Sum.map PX.homeo id (PXD.homeo z)) = Sum.map id PY.homeo (PAY.homeo z))
    (h2 : ∀ i, Equiv.sumAssoc A.index B.index D.index
      (Sum.map PX.indexEquiv id (PXD.indexEquiv i)) = Sum.map id PY.indexEquiv (PAY.indexEquiv i))
    (l : A.index → SimpleClass C) (m : B.index → SimpleClass C) (n : D.index → SimpleClass C)
    (hl : unionLab PXD (unionLab PX l m) n = unionLab PAY l (unionLab PY m n))
    (x : core.space A l) (y : core.space B m) (z : core.space D n) :
    congrLab (core.space Z) hl
        ((core.unionIso PXD _ n).symm ((core.unionIso PX l m).symm (x ⊗ₜ y) ⊗ₜ z)) =
      (core.unionIso PAY l _).symm (x ⊗ₜ (core.unionIso PY m n).symm (y ⊗ₜ z)) := by
  have h := core.unionIso_assoc PX PXD PY PAY h1 h2 l m n hl
    ((core.unionIso PXD _ n).symm ((core.unionIso PX l m).symm (x ⊗ₜ y) ⊗ₜ z))
  simp only [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    LinearMap.id_apply, TensorProduct.assoc_tmul] at h
  rw [LinearEquiv.eq_symm_apply]
  refine (TensorProduct.congr (LinearEquiv.refl ℂ (core.space A l))
    (core.unionIso PY m n)).injective ?_
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply]
  exact h.symm

/-- The empty surface as unit, on inverse isomorphisms. -/
theorem unionIso_empty_symm {S E : ParametrizedSurface} [IsEmpty E.surface.carrier]
    (P : Union S E S) (h1 : ∀ x, P.homeo x = Sum.inl x) (h2 : ∀ i, P.indexEquiv i = Sum.inl i)
    (l : S.index → SimpleClass C) (m : E.index → SimpleClass C) (hl : l = unionLab P l m)
    (x : core.space S l) :
    congrLab (core.space S) hl x =
      (core.unionIso P l m).symm (x ⊗ₜ (core.emptyIso E m).symm 1) := by
  rw [LinearEquiv.eq_symm_apply]
  exact core.unionIso_empty P h1 h2 l m hl x

/-- Symmetry of disjoint unions, on inverse isomorphisms. -/
theorem unionIso_comm_symm {S T X : ParametrizedSurface} (P : Union S T X) (P' : Union T S X)
    (h1 : ∀ x, P'.homeo x = (P.homeo x).swap)
    (h2 : ∀ i, P'.indexEquiv i = (P.indexEquiv i).swap)
    (l : S.index → SimpleClass C) (m : T.index → SimpleClass C)
    (hl : unionLab P l m = unionLab P' m l) (x : core.space S l) (y : core.space T m) :
    congrLab (core.space X) hl ((core.unionIso P l m).symm (x ⊗ₜ y)) =
      (core.unionIso P' m l).symm (y ⊗ₜ x) := by
  rw [LinearEquiv.eq_symm_apply, core.unionIso_comm P P' h1 h2 l m hl,
    LinearEquiv.apply_symm_apply, TensorProduct.comm_tmul]

/-- Gluing and disjoint union, on inverse isomorphisms. -/
theorem glue_union_symm {S S' T X X' : ParametrizedSurface} {a b : S.index} (G : Gluing S a b S')
    (P : Union S T X) (P' : Union S' T X')
    (G' : Gluing X (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) X')
    (h1 : ∀ x ∈ X.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
    (h2 : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))
    (l : S'.index → SimpleClass C) (m : T.index → SimpleClass C) (p q : SimpleClass C)
    (c : q.out ⊗ p.out ⟶ 𝟙_ C)
    (hl : unionLab P (glueLab G p q l) m = glueLab G' p q (unionLab P' l m))
    (x : core.space S (glueLab G p q l)) (y : core.space T m) :
    core.glue G' _ p q c (congrLab (core.space X) hl ((core.unionIso P _ m).symm (x ⊗ₜ y))) =
      (core.unionIso P' l m).symm (core.glue G l p q c x ⊗ₜ y) := by
  rw [LinearEquiv.eq_symm_apply, core.glue_union G P P' G' h1 h2 l m p q c hl.symm,
    congrLab_trans, congrLab_refl, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul]
  rfl

end LabelCore

end BordismPresentation.ModularFunctor

end
