/-
Tests for the Deligne tensor product of functors.
-/
import Canon.TensorCat.DeligneFunctor
import Canon.TensorCat.DeligneTensor.Sanity
import Canon.TensorCat.LocallyFiniteDeligne
import Canon.Lemmas.TensorCat.DeligneFunctorVect
import Canon.Lemmas.TensorCat.DeligneUnique
import Canon.Lemmas.TensorCat.Finite.DeligneExistence

/-!
# Tests for the Deligne tensor product of functors

Examples: on finite-dimensional vector spaces, where the tensor product exhibits `Vect` as
`Vect ⊠ Vect`, the product of the functors `V ⊗ –` and `W ⊗ –` is `(V ⊗ W) ⊗ –`, and the
product of two identity functors is the identity functor.
Values: a product of `V ⊗ –` and `W ⊗ –` multiplies dimensions by `dim V * dim W`.
Non-examples: the identity functor is not a product of `V ⊗ –` and the identity unless `V` is
a line; the zero functor is not a product of two identity functors.
Properties: a product of two right exact linear functors exists as soon as the two Deligne
tensor products do, in particular for finite linear abelian categories; it is unique up to an
isomorphism, and the isomorphism compatible with given comparison isomorphisms is unique; the
functors with the property form a full isomorphism class; `id ⊠ id` is the identity, and a
product of identity functors between two Deligne tensor products of the same categories is an
equivalence; products compose; on the objects `T (V, W)` the product is `T' (F V, G W)`.
-/

namespace CategoryTheory.Abelian.DeligneFunctorSanity

open TensorCat CategoryTheory.Limits MonoidalCategory Module

open scoped ZeroObject

universe w v u

section General

variable {k : Type w} [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
variable {C' : Type u} [Category.{v} C'] [Preadditive C'] [Linear k C']
variable {D' : Type u} [Category.{v} D'] [Preadditive D'] [Linear k D']
variable {E' : Type u} [Category.{v} E'] [Preadditive E'] [Linear k E']

/-- Property, existence. Two right exact linear functors between the factors of two Deligne
tensor products have a Deligne tensor product. -/
theorem exists_isDeligneTensorOfFunctors {T : C ⥤ D ⥤ E} {T' : C' ⥤ D' ⥤ E'}
    (hT : IsDeligneTensorProduct k T) (hT' : IsDeligneTensorProduct k T') {F : C ⥤ C'}
    {G : D ⥤ D'} (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G) :
    ∃ H : E ⥤ E', IsDeligneTensorOfFunctors k T T' F G H := by
  obtain ⟨a, ha⟩ := hT'.abelian
  subst ha
  obtain ⟨H, hH, ⟨e⟩⟩ := DeligneTensorSanity.exists_factorization hT
    (F ⋙ T' ⋙ (Functor.whiskeringLeft D D' E').obj G) (hT'.isRightExactBilinear.precomp hF hG)
  exact ⟨H, ⟨hT, hT', hF, hG, hH, ⟨e⟩⟩⟩

/-- Property, uniqueness. Two Deligne tensor products of the same two functors are
isomorphic. -/
theorem nonempty_iso {T : C ⥤ D ⥤ E} {T' : C' ⥤ D' ⥤ E'} {F : C ⥤ C'} {G : D ⥤ D'}
    {H H' : E ⥤ E'} (h : IsDeligneTensorOfFunctors k T T' F G H)
    (h' : IsDeligneTensorOfFunctors k T T' F G H') : Nonempty (H ≅ H') := by
  obtain ⟨a, ha⟩ := h.target.abelian
  subst ha
  obtain ⟨e⟩ := h.nonempty_iso
  obtain ⟨e'⟩ := h'.nonempty_iso
  exact DeligneTensorSanity.factorization_unique h.source h.isRightExactLinear
    h'.isRightExactLinear (e ≪≫ e'.symm)

/-- Property, uniqueness of the isomorphism. Between two Deligne tensor products `H` and `H'`
of the same functors, with comparison isomorphisms `e` and `e'` to `(V, W) ↦ T' (F V, G W)`,
there is exactly one natural transformation that is `e` followed by the inverse of `e'` on
the objects `T (V, W)`. -/
theorem existsUnique_natTrans {T : C ⥤ D ⥤ E} {T' : C' ⥤ D' ⥤ E'} {F : C ⥤ C'}
    {G : D ⥤ D'} {H H' : E ⥤ E'} (h : IsDeligneTensorOfFunctors k T T' F G H)
    (h' : IsDeligneTensorOfFunctors k T T' F G H')
    (e : T ⋙ (Functor.whiskeringRight D E E').obj H ≅
      F ⋙ T' ⋙ (Functor.whiskeringLeft D D' E').obj G)
    (e' : T ⋙ (Functor.whiskeringRight D E E').obj H' ≅
      F ⋙ T' ⋙ (Functor.whiskeringLeft D D' E').obj G) :
    ∃! θ : H ⟶ H', ∀ (X : C) (Y : D),
      θ.app ((T.obj X).obj Y) = ((e.hom ≫ e'.inv).app X).app Y := by
  obtain ⟨a, ha⟩ := h.target.abelian
  subst ha
  exact DeligneTensorSanity.existsUnique_natTrans h.source h.isRightExactLinear
    h'.isRightExactLinear (e.hom ≫ e'.inv)

/-- Property. A functor isomorphic to a Deligne tensor product of two functors is one. -/
theorem of_iso {T : C ⥤ D ⥤ E} {T' : C' ⥤ D' ⥤ E'} {F : C ⥤ C'} {G : D ⥤ D'}
    {H H' : E ⥤ E'} (h : IsDeligneTensorOfFunctors k T T' F G H) (i : H ≅ H') :
    IsDeligneTensorOfFunctors k T T' F G H' := by
  obtain ⟨e⟩ := h.nonempty_iso
  exact ⟨h.source, h.target, h.left, h.right, h.isRightExactLinear.of_iso i,
    ⟨(Functor.isoWhiskerLeft T ((Functor.whiskeringRight D E E').mapIso i)).symm ≪≫ e⟩⟩

/-- Property. The Deligne tensor products of two functors form exactly one isomorphism class
of functors. -/
theorem iff_nonempty_iso {T : C ⥤ D ⥤ E} {T' : C' ⥤ D' ⥤ E'} {F : C ⥤ C'} {G : D ⥤ D'}
    {H H' : E ⥤ E'} (h : IsDeligneTensorOfFunctors k T T' F G H) :
    IsDeligneTensorOfFunctors k T T' F G H' ↔ Nonempty (H ≅ H') :=
  ⟨fun h' => nonempty_iso h h', fun ⟨i⟩ => of_iso h i⟩

/-- Property, the values on the objects `V ⊠ W`. A Deligne tensor product of `F` and `G`
sends `T (V, W)` to an object isomorphic to `T' (F V, G W)`. -/
theorem nonempty_iso_obj {T : C ⥤ D ⥤ E} {T' : C' ⥤ D' ⥤ E'} {F : C ⥤ C'} {G : D ⥤ D'}
    {H : E ⥤ E'} (h : IsDeligneTensorOfFunctors k T T' F G H) (X : C) (Y : D) :
    Nonempty (H.obj ((T.obj X).obj Y) ≅ (T'.obj (F.obj X)).obj (G.obj Y)) := by
  obtain ⟨e⟩ := h.nonempty_iso
  exact ⟨(e.app X).app Y⟩

/-- Property, `id ⊠ id`. The identity functor of a Deligne tensor product is a Deligne tensor
product of the identity functors of the two factors. -/
theorem id {T : C ⥤ D ⥤ E} (hT : IsDeligneTensorProduct k T) :
    IsDeligneTensorOfFunctors k T T (𝟭 C) (𝟭 D) (𝟭 E) :=
  ⟨hT, hT, isRightExactLinear_id, isRightExactLinear_id, isRightExactLinear_id,
    ⟨NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => Iso.refl _))⟩⟩

/-- Property. Every Deligne tensor product of the two identity functors is isomorphic to the
identity functor. -/
theorem nonempty_iso_id {T : C ⥤ D ⥤ E} {H : E ⥤ E}
    (h : IsDeligneTensorOfFunctors k T T (𝟭 C) (𝟭 D) H) : Nonempty (H ≅ 𝟭 E) :=
  nonempty_iso h (id h.source)

/-- Property. Between two Deligne tensor products of the same two categories, a Deligne
tensor product of the identity functors is an equivalence of categories. -/
theorem isEquivalence_of_id {T : C ⥤ D ⥤ E} {T' : C ⥤ D ⥤ E'} {H : E ⥤ E'}
    (h : IsDeligneTensorOfFunctors k T T' (𝟭 C) (𝟭 D) H) : H.IsEquivalence := by
  obtain ⟨e⟩ := h.nonempty_iso
  have i : T' ≅ 𝟭 C ⋙ T' ⋙ (Functor.whiskeringLeft D D E').obj (𝟭 D) :=
    NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => Iso.refl _))
  exact h.source.isEquivalence_of_postcomp H h.isRightExactLinear
    (h.target.of_iso (i ≪≫ e.symm))

variable {C'' : Type u} [Category.{v} C''] [Preadditive C''] [Linear k C'']
variable {D'' : Type u} [Category.{v} D''] [Preadditive D''] [Linear k D'']
variable {E'' : Type u} [Category.{v} E''] [Preadditive E''] [Linear k E'']

/-- Property, composition. A composite of Deligne tensor products is a Deligne tensor product
of the composites: `(F' ⊠ G') ∘ (F ⊠ G)` is `(F' ∘ F) ⊠ (G' ∘ G)`. -/
theorem comp {T : C ⥤ D ⥤ E} {T' : C' ⥤ D' ⥤ E'} {T'' : C'' ⥤ D'' ⥤ E''} {F : C ⥤ C'}
    {G : D ⥤ D'} {H : E ⥤ E'} {F' : C' ⥤ C''} {G' : D' ⥤ D''} {H' : E' ⥤ E''}
    (h : IsDeligneTensorOfFunctors k T T' F G H)
    (h' : IsDeligneTensorOfFunctors k T' T'' F' G' H') :
    IsDeligneTensorOfFunctors k T T'' (F ⋙ F') (G ⋙ G') (H ⋙ H') := by
  obtain ⟨e⟩ := h.nonempty_iso
  obtain ⟨e'⟩ := h'.nonempty_iso
  refine ⟨h.source, h'.target, h.left.comp h'.left, h.right.comp h'.right,
    h.isRightExactLinear.comp h'.isRightExactLinear, ⟨?_⟩⟩
  refine NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun Y => H'.mapIso ((e.app X).app Y) ≪≫ (e'.app (F.obj X)).app (G.obj Y)) ?_) ?_
  · intro Y Y' g
    have h1 := (e.hom.app X).naturality g
    have h2 := (e'.hom.app (F.obj X)).naturality (G.map g)
    dsimp at h1 h2 ⊢
    rw [← H'.map_comp_assoc, h1, H'.map_comp_assoc, h2, Category.assoc]
  · intro X X' f
    ext Y
    have h1 := congrArg (fun t => t.app Y) (e.hom.naturality f)
    have h2 := congrArg (fun t => t.app (G.obj Y)) (e'.hom.naturality (F.map f))
    dsimp at h1 h2 ⊢
    rw [← H'.map_comp_assoc, h1, H'.map_comp_assoc, h2, Category.assoc]

/-- Link with the Deligne tensor product of locally finite abelian categories, the setting
of the source: there the two functors of two variables of a Deligne tensor product of
functors are Deligne tensor products in the sense of
`TensorCat.IsLocallyFiniteDeligneProduct`. -/
theorem isLocallyFiniteDeligneProduct [IsLocallyFinite k C] [IsLocallyFinite k D]
    [IsLocallyFinite k C'] [IsLocallyFinite k D'] {E : Type u} [Category.{v} E] [Abelian E]
    [Linear k E] {E' : Type u} [Category.{v} E'] [Abelian E'] [Linear k E'] {T : C ⥤ D ⥤ E}
    {T' : C' ⥤ D' ⥤ E'} {F : C ⥤ C'} {G : D ⥤ D'} {H : E ⥤ E'}
    (h : IsDeligneTensorOfFunctors k T T' F G H) :
    IsLocallyFiniteDeligneProduct k T ∧ IsLocallyFiniteDeligneProduct k T' :=
  ⟨⟨h.source.isRightExactBilinear, h.source.isEquivalence⟩,
    ⟨h.target.isRightExactBilinear, h.target.isEquivalence⟩⟩

end General

section Finite

variable (k : Type w) [Field k]

/-- Property, existence in the setting of the source. Two right exact linear functors between
finite linear abelian categories have a Deligne tensor product, between suitable Deligne
tensor products of these categories. -/
theorem exists_of_isFiniteAbelian {C : Type (v + 1)} [Category.{v} C] [Preadditive C]
    [Linear k C] [IsFiniteAbelian k C] {D : Type (v + 1)} [Category.{v} D] [Preadditive D]
    [Linear k D] [IsFiniteAbelian k D] {C' : Type (v + 1)} [Category.{v} C'] [Preadditive C']
    [Linear k C'] [IsFiniteAbelian k C'] {D' : Type (v + 1)} [Category.{v} D']
    [Preadditive D'] [Linear k D'] [IsFiniteAbelian k D'] {F : C ⥤ C'} {G : D ⥤ D'}
    (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G) :
    ∃ (E : Type (v + 1)) (_ : Category.{v} E) (_ : Preadditive E) (_ : Linear k E)
      (E' : Type (v + 1)) (_ : Category.{v} E') (_ : Preadditive E') (_ : Linear k E')
      (T : C ⥤ D ⥤ E) (T' : C' ⥤ D' ⥤ E') (H : E ⥤ E'),
      IsDeligneTensorOfFunctors k T T' F G H := by
  obtain ⟨E, _, _, _, T, -, hT⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct k C D
  obtain ⟨E', _, _, _, T', -, hT'⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct k C' D'
  obtain ⟨H, hH⟩ := exists_isDeligneTensorOfFunctors hT hT' hF hG
  exact ⟨E, _, _, _, E', _, _, _, T, T', H, hH⟩

end Finite

section Vect

variable (k : Type w) [Field k]

/-- Example. On finite-dimensional vector spaces, with the tensor product as the Deligne
tensor product `Vect ⊠ Vect = Vect`, the functor `(V ⊗ W) ⊗ –` is a Deligne tensor product of
the functors `V ⊗ –` and `W ⊗ –`. -/
theorem tensorLeft_tensorLeft (V W : FGModuleCat.{w} k) :
    IsDeligneTensorOfFunctors k (curriedTensor (FGModuleCat.{w} k))
      (curriedTensor (FGModuleCat.{w} k)) (tensorLeft V) (tensorLeft W) (tensorLeft (V ⊗ W)) :=
  ⟨FiniteModules.isDeligneTensorProduct_curriedTensor k,
    FiniteModules.isDeligneTensorProduct_curriedTensor k,
    fgModuleCat_isRightExactLinear_tensorLeft k V, fgModuleCat_isRightExactLinear_tensorLeft k W,
    fgModuleCat_isRightExactLinear_tensorLeft k (V ⊗ W), ⟨tensorLeftTensorIso V W⟩⟩

/-- Example. On finite-dimensional vector spaces the identity functor is a Deligne tensor
product of the identity functor with itself. -/
theorem id_fgModuleCat :
    IsDeligneTensorOfFunctors k (curriedTensor (FGModuleCat.{w} k))
      (curriedTensor (FGModuleCat.{w} k)) (𝟭 _) (𝟭 _) (𝟭 _) :=
  id (FiniteModules.isDeligneTensorProduct_curriedTensor k)

/-- Value. A Deligne tensor product of the functors `V ⊗ –` and `W ⊗ –` on finite-dimensional
vector spaces multiplies dimensions by `dim V * dim W`. -/
theorem finrank_obj {V W : FGModuleCat.{w} k} {H : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k}
    (h : IsDeligneTensorOfFunctors k (curriedTensor (FGModuleCat.{w} k))
      (curriedTensor (FGModuleCat.{w} k)) (tensorLeft V) (tensorLeft W) H)
    (X : FGModuleCat.{w} k) :
    finrank k (H.obj X) = finrank k V * finrank k W * finrank k X := by
  obtain ⟨e⟩ := h.nonempty_iso
  have i : H.obj X ≅ (V ⊗ X) ⊗ (W ⊗ 𝟙_ (FGModuleCat.{w} k)) :=
    H.mapIso (ρ_ X).symm ≪≫ (e.app X).app (𝟙_ (FGModuleCat.{w} k))
  rw [fgModuleCat_finrank_eq_of_iso i, Witnesses.fgModuleCat_finrank_tensor,
    Witnesses.fgModuleCat_finrank_tensor, Witnesses.fgModuleCat_finrank_tensor,
    Witnesses.fgModuleCat_finrank_unit]
  ring

/-- Non-example. On finite-dimensional vector spaces the identity functor is not a Deligne
tensor product of `V ⊗ –` and the identity functor, unless `V` has dimension one. -/
theorem not_tensorLeft_id_id (V : FGModuleCat.{w} k) (hV : finrank k V ≠ 1) :
    ¬ IsDeligneTensorOfFunctors k (curriedTensor (FGModuleCat.{w} k))
      (curriedTensor (FGModuleCat.{w} k)) (tensorLeft V) (𝟭 _) (𝟭 _) := by
  intro h
  obtain ⟨e⟩ := h.nonempty_iso
  have i : (𝟙_ (FGModuleCat.{w} k)) ⊗ (𝟙_ (FGModuleCat.{w} k)) ≅
      (V ⊗ 𝟙_ (FGModuleCat.{w} k)) ⊗ (𝟙_ (FGModuleCat.{w} k)) :=
    (e.app (𝟙_ (FGModuleCat.{w} k))).app (𝟙_ (FGModuleCat.{w} k))
  have hi := fgModuleCat_finrank_eq_of_iso i
  rw [Witnesses.fgModuleCat_finrank_tensor, Witnesses.fgModuleCat_finrank_tensor,
    Witnesses.fgModuleCat_finrank_tensor, Witnesses.fgModuleCat_finrank_unit] at hi
  omega

/-- Property on vector spaces. Whatever the two functors of two variables and the two
factors are, two Deligne tensor products of the same functors on finite-dimensional vector
spaces are isomorphic. -/
theorem nonempty_iso_fgModuleCat
    {T T' : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k ⥤ FGModuleCat.{w} k}
    {F G H H' : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k}
    (h : IsDeligneTensorOfFunctors k T T' F G H)
    (h' : IsDeligneTensorOfFunctors k T T' F G H') : Nonempty (H ≅ H') :=
  nonempty_iso h h'

/-- Property on vector spaces. A Deligne tensor product of the two identity functors of
finite-dimensional vector spaces, with respect to any two functors of two variables, is an
equivalence of categories. -/
theorem isEquivalence_of_id_fgModuleCat
    {T T' : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k ⥤ FGModuleCat.{w} k}
    {H : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k}
    (h : IsDeligneTensorOfFunctors k T T' (𝟭 _) (𝟭 _) H) : H.IsEquivalence :=
  isEquivalence_of_id h

/-- Non-example. On finite-dimensional vector spaces the zero functor is not a Deligne tensor
product of the identity functor with itself. -/
theorem not_id_id_const_zero :
    ¬ IsDeligneTensorOfFunctors k (curriedTensor (FGModuleCat.{w} k))
      (curriedTensor (FGModuleCat.{w} k)) (𝟭 _) (𝟭 _)
      ((Functor.const (FGModuleCat.{w} k)).obj (0 : FGModuleCat.{w} k)) :=
  fun h => fgModuleCat_not_isEquivalence_const_zero k (isEquivalence_of_id h)

end Vect

end CategoryTheory.Abelian.DeligneFunctorSanity
