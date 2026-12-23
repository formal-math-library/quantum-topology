/-
Tests for the relative Deligne tensor product.
-/
import Canon.Lemmas.TensorCat.FiniteModules.RelativeDeligne
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.BimoduleFunctorCategory
import Canon.TensorCat.RelativeDeligne
import Canon.TensorCat.TC.Vect
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

namespace TensorCat.RelativeDeligneSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped ZeroObject

universe w v u

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A relative Deligne tensor product has a zero object: it is an abelian category. -/
theorem hasZeroObject {B : BalancedFunctor k C M N P} (h : IsRelativeDeligneProduct k B) :
    HasZeroObject P := by
  obtain ⟨a, -⟩ := h.abelian
  infer_instance

/-- The factorization property: every balanced functor from `M × N` to an abelian category
is isomorphic to the universal one followed by a right exact linear functor. -/
theorem exists_factorization {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneProduct k B) {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]
    (F : BalancedFunctor k C M N L) :
    ∃ (G : P ⥤ L) (hG : IsRightExactLinear k G), Nonempty (B.postcomp G hG ≅ F) := by
  have := h.isEquivalence L
  exact ⟨((B.postcompFunctor L).objPreimage F).obj,
    ((B.postcompFunctor L).objPreimage F).property,
    ⟨(B.postcompFunctor L).objObjPreimageIso F⟩⟩

/-- The objects `B (m, n)` detect natural transformations: two transformations between
right exact linear functors on a relative Deligne tensor product that agree on these objects
are equal. -/
theorem natTrans_ext {B : BalancedFunctor k C M N P} (h : IsRelativeDeligneProduct k B)
    {L : Type u} [Category.{v} L] [Abelian L] [Linear k L] {G G' : P ⥤ L}
    (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G') (θ θ' : G ⟶ G')
    (hθ : ∀ (m : M) (n : N),
      θ.app ((B.functor.obj m).obj n) = θ'.app ((B.functor.obj m).obj n)) : θ = θ' := by
  have := h.isEquivalence L
  let a : (⟨G, hG⟩ : (rightExactLinear k P L).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ
  let a' : (⟨G, hG⟩ : (rightExactLinear k P L).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ'
  have e : (B.postcompFunctor L).map a = (B.postcompFunctor L).map a' := by
    apply BalancedFunctor.Hom.ext
    ext m n
    exact hθ m n
  exact congrArg (fun t => t.hom) ((B.postcompFunctor L).map_injective e)

/-- The factorization is unique up to isomorphism: two right exact linear functors with
isomorphic composites with the universal balanced functor are isomorphic. -/
theorem factorization_unique {B : BalancedFunctor k C M N P} (h : IsRelativeDeligneProduct k B)
    {L : Type u} [Category.{v} L] [Abelian L] [Linear k L] {G G' : P ⥤ L}
    (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (e : B.postcomp G hG ≅ B.postcomp G' hG') : Nonempty (G ≅ G') := by
  have := h.isEquivalence L
  exact ⟨(rightExactLinear k P L).ι.mapIso
    ((B.postcompFunctor L).preimageIso (X := ⟨G, hG⟩) (Y := ⟨G', hG'⟩) e)⟩

/-- Every balanced transformation between two composites of a universal balanced functor
with right exact linear functors is induced by exactly one natural transformation of these
functors. -/
theorem existsUnique_natTrans {B : BalancedFunctor k C M N P} (h : IsRelativeDeligneProduct k B)
    {L : Type u} [Category.{v} L] [Abelian L] [Linear k L] {G G' : P ⥤ L}
    (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (β : B.postcomp G hG ⟶ B.postcomp G' hG') :
    ∃! θ : G ⟶ G', ∀ (m : M) (n : N),
      θ.app ((B.functor.obj m).obj n) = (β.natTrans.app m).app n := by
  have := h.isEquivalence L
  obtain ⟨a, ha⟩ := (B.postcompFunctor L).map_surjective
    (show (B.postcompFunctor L).obj ⟨G, hG⟩ ⟶ (B.postcompFunctor L).obj ⟨G', hG'⟩ from β)
  refine ⟨a.hom, fun m n => ?_, fun θ hθ => ?_⟩
  · rw [← ha]
    rfl
  · refine natTrans_ext h hG hG' θ a.hom fun m n => ?_
    rw [hθ, ← ha]
    rfl

/-- The universal property does not depend on the balanced functor beyond its isomorphism
class. -/
theorem of_iso {B B' : BalancedFunctor k C M N P} (φ : B ≅ B')
    (h : IsRelativeDeligneProduct k B) : IsRelativeDeligneProduct k B' :=
  h.of_iso φ

variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- A universal balanced functor followed by a right exact linear functor `G` is again
universal exactly when `G` is an equivalence of categories. -/
theorem postcomp_iff_isEquivalence {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneProduct k B) (G : P ⥤ P') (hG : IsRightExactLinear k G) :
    IsRelativeDeligneProduct k (B.postcomp G hG) ↔ G.IsEquivalence :=
  ⟨h.isEquivalence_of_postcomp G hG, fun _ => h.postcomp_of_isEquivalence G hG⟩

/-- The relative Deligne tensor product is unique up to equivalence: any two universal
balanced functors out of `M × N` differ by a right exact linear equivalence between their
targets. -/
theorem exists_equivalence {B : BalancedFunctor k C M N P} {B' : BalancedFunctor k C M N P'}
    (h : IsRelativeDeligneProduct k B) (h' : IsRelativeDeligneProduct k B') :
    ∃ (e : P ≌ P') (he : IsRightExactLinear k e.functor),
      Nonempty (B.postcomp e.functor he ≅ B') :=
  h.exists_equivalence h'

/-- A universal balanced functor into a category with a nonzero object, followed by the
zero functor, is a balanced functor that is not universal. -/
theorem not_isRelativeDeligneProduct_postcomp_const {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneProduct k B) {p : P} (hp : ¬ IsZero p) {z : P} (hz : IsZero z) :
    ¬ IsRelativeDeligneProduct k
      (B.postcomp ((Functor.const P).obj z) (isRightExactLinear_const_of_isZero hz)) := by
  intro h'
  have := h.isEquivalence_of_postcomp _ _ h'
  refine hp ((IsZero.iff_id_eq_zero p).2 (((Functor.const P).obj z).map_injective ?_))
  exact hz.eq_of_src _ _

/-- The relative Deligne tensor product with a zero category is a zero category: if every
object of `M` is a zero object, so is every object of a relative Deligne tensor product of
`M` and `N`, since its identity functor and its zero functor have isomorphic composites with
the universal balanced functor. -/
theorem isZero_of_forall_isZero_left {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneProduct k B) (hM : ∀ m : M, IsZero m) (X : P) : IsZero X := by
  obtain ⟨a, rfl⟩ := h.abelian
  have hz : ∀ (m : M) (n : N), IsZero ((B.functor.obj m).obj n) := fun m n => by
    have := (B.isRightExactBilinear.2 n).1
    exact (B.functor.flip.obj n).map_isZero (hM m)
  have hzero : IsRightExactLinear k ((Functor.const P).obj (0 : P)) :=
    isRightExactLinear_const_of_isZero (isZero_zero P)
  let e : (B.postcomp (𝟭 P) isRightExactLinear_id).functor ≅
      (B.postcomp ((Functor.const P).obj 0) hzero).functor :=
    NatIso.ofComponents
      (fun m => NatIso.ofComponents (fun n => (hz m n).isoZero)
        (fun _ => (isZero_zero P).eq_of_tgt _ _))
      (fun _ => NatTrans.ext (funext fun _ => (isZero_zero P).eq_of_tgt _ _))
  obtain ⟨i⟩ := factorization_unique h isRightExactLinear_id hzero
    (BalancedFunctor.isoMk e fun m c n => (isZero_zero P).eq_of_tgt _ _)
  exact (isZero_zero P).of_iso (i.app X)

/-- A universal balanced functor vanishes at no pair of objects at which some balanced
functor to an abelian category does not vanish. -/
theorem not_isZero_obj {B : BalancedFunctor k C M N P} (h : IsRelativeDeligneProduct k B)
    {L : Type u} [Category.{v} L] [Abelian L] [Linear k L] (F : BalancedFunctor k C M N L)
    {m : M} {n : N} (hF : ¬ IsZero ((F.functor.obj m).obj n)) :
    ¬ IsZero ((B.functor.obj m).obj n) := by
  intro hB
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_factorization h F
  have := hG.1
  exact hF ((G.map_isZero hB).of_iso
    (((BalancedFunctor.functorIso e).app m).app n).symm)

end

section functoriality

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalRightAction C M']
variable {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction C N']
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- The restriction of a balanced functor `B` on `M' × N'` along a functor `F : M ⥤ M'` that
commutes with the right actions of `C` and a functor `G : N ⥤ N'` that commutes with the left
actions, both right exact linear: the functor `(m, n) ↦ B (F m, G n)` on `M × N`, balanced by
`B (F (m ⊙ᵣ c), G n) ≅ B (F m ⊙ᵣ c, G n) ≅ B (F m, c ⊙ₗ G n) ≅ B (F m, G (c ⊙ₗ n))`: the
lineator of `F`, the balancing of `B` and the lineator of `G`. -/
noncomputable def restrict (B : BalancedFunctor k C M' N' P') (F : M ⥤ M') [F.RightLinear C]
    (hF : IsRightExactLinear k F) (G : N ⥤ N') [G.LeftLinear C]
    (hG : IsRightExactLinear k G) : BalancedFunctor k C M N P' where
  functor := F ⋙ B.functor ⋙ (Functor.whiskeringLeft N N' P').obj G
  isRightExactBilinear :=
    ⟨fun m => hG.comp (B.isRightExactBilinear.1 (F.obj m)),
      fun n => hF.comp (B.isRightExactBilinear.2 (G.obj n))⟩
  balancing m c n :=
    (B.functor.mapIso (Functor.RightLinear.μᵣIso F m c).symm).app (G.obj n) ≪≫
      B.balancing (F.obj m) c (G.obj n) ≪≫
        (B.functor.obj (F.obj m)).mapIso (Functor.LeftLinear.μₗIso G c n)
  balancing_naturality f g h := B.restrictBalancing_naturality F G f g h
  pentagon m c c' n := B.restrictBalancing_pentagon F G m c c' n
  triangle m n := B.restrictBalancing_triangle F G m n

/-- The relative Deligne tensor product is functorial in the two module categories: for
relative Deligne tensor products `B : M × N → P` and `B' : M' × N' → P'` over `C`, a right
module functor `F : M ⥤ M'` and a left module functor `G : N ⥤ N'` induce a right exact
linear functor `H : P ⥤ P'` with `H (B (m, n)) ≅ B' (F m, G n)`, compatibly with the
balancings. By `factorization_unique` such an `H` is unique up to isomorphism. -/
theorem exists_functor_restrict {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneProduct k B) {B' : BalancedFunctor k C M' N' P'}
    (h' : IsRelativeDeligneProduct k B') (F : M ⥤ M') [F.RightLinear C]
    (hF : IsRightExactLinear k F) (G : N ⥤ N') [G.LeftLinear C]
    (hG : IsRightExactLinear k G) :
    ∃ (H : P ⥤ P') (hH : IsRightExactLinear k H),
      Nonempty (B.postcomp H hH ≅ restrict B' F hF G hG) := by
  obtain ⟨a', ha'⟩ := h'.abelian
  subst ha'
  exact exists_factorization h (restrict B' F hF G hG)

attribute [local instance] TensorCat.rightLinearId TensorCat.leftLinearId in
/-- The identity law of this functoriality: a right exact linear functor `H : P ⥤ P` induced
by the two identity functors, with their identity lineators, on a relative Deligne tensor
product `B : M × N → P` is isomorphic to the identity functor. -/
theorem functor_restrict_id {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneProduct k B) (H : P ⥤ P) (hH : IsRightExactLinear k H)
    (e : B.postcomp H hH ≅
      restrict B (𝟭 M) isRightExactLinear_id (𝟭 N) isRightExactLinear_id) :
    Nonempty (H ≅ 𝟭 P) := by
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  have i : restrict B (𝟭 M) isRightExactLinear_id (𝟭 N) isRightExactLinear_id ≅
      B.postcomp (𝟭 P) isRightExactLinear_id :=
    BalancedFunctor.isoMk (Iso.refl _) fun m c n => by
      change ((B.functor.map (𝟙 (m ⊙ᵣ c))).app n ≫ (B.balancing m c n).hom ≫
        (B.functor.obj m).map (𝟙 (c ⊙ₗ n))) ≫ 𝟙 _ = 𝟙 _ ≫ (B.balancing m c n).hom
      simp
  exact factorization_unique h hH isRightExactLinear_id (e ≪≫ i)

end functoriality

section unitLaws

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k]

/-- The left unit law for finite bimodule categories: the action functor `C × M → M` of a
finite bimodule category `M`, balanced by the associator of the action, exhibits `M` as a
relative Deligne tensor product of `C` and `M` over `C`. -/
theorem leftAction_finBimodCat {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    ∃ (B : BalancedFunctor k C.carrier C.carrier M.carrier M.carrier)
      (e : B.functor ≅ MonoidalLeftAction.curriedAction C.carrier M.carrier),
      (∀ (c c' : C.carrier) (m : M.carrier),
        (B.balancing c c' m).hom ≫ (e.hom.app c).app (c' ⊙ₗ m) =
          (e.hom.app (c ⊗ c')).app m ≫ (αₗ c c' m).hom) ∧
      IsRelativeDeligneProduct k B := by
  refine ⟨BalancedFunctor.ofLeftAction k C.carrier M.carrier M.leftAction_bilinear,
    Iso.refl _, fun c c' m => ?_,
    isRelativeDeligneProduct_ofLeftAction _ M.isFiniteAbelian.abelian⟩
  change (αₗ c c' m).hom ≫ 𝟙 _ = 𝟙 _ ≫ (αₗ c c' m).hom
  rw [Category.comp_id, Category.id_comp]

/-- The right unit law for finite bimodule categories: the action functor `M × D → M` of a
finite bimodule category `M`, balanced by the inverse associator of the action, exhibits
`M` as a relative Deligne tensor product of `M` and `D` over `D`. -/
theorem rightAction_finBimodCat {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D) :
    ∃ (B : BalancedFunctor k D.carrier M.carrier D.carrier M.carrier)
      (e : B.functor ≅ (MonoidalRightAction.curriedAction D.carrier M.carrier).flip),
      (∀ (m : M.carrier) (d d' : D.carrier),
        (B.balancing m d d').hom ≫ (e.hom.app m).app (d ⊗ d') =
          (e.hom.app (m ⊙ᵣ d)).app d' ≫ (αᵣ m d d').inv) ∧
      IsRelativeDeligneProduct k B := by
  refine ⟨BalancedFunctor.ofRightAction k D.carrier M.carrier M.rightAction_bilinear,
    Iso.refl _, fun m d d' => ?_,
    isRelativeDeligneProduct_ofRightAction _ M.isFiniteAbelian.abelian⟩
  change (αᵣ m d d').inv ≫ 𝟙 _ = 𝟙 _ ≫ (αᵣ m d d').inv
  rw [Category.comp_id, Category.id_comp]

/-- The tensor product `Vect × Vect → Vect` of finite-dimensional vector spaces, balanced
by the associator, is a relative Deligne tensor product of `Vect` with itself over
`Vect`. -/
theorem isRelativeDeligneProduct_tensor_vect (k : Type w) [Field k] :
    ∃ (B : BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k)
        (FGModuleCat.{w} k)) (e : B.functor ≅ curriedTensor (FGModuleCat.{w} k)),
      (∀ X Y Z : FGModuleCat.{w} k,
        (B.balancing X Y Z).hom ≫ (e.hom.app X).app (Y ⊗ Z) =
          (e.hom.app (X ⊗ Y)).app Z ≫ (α_ X Y Z).hom) ∧
      IsRelativeDeligneProduct k B := by
  refine ⟨BalancedFunctor.ofLeftAction k (FGModuleCat.{w} k) (FGModuleCat.{w} k)
      (isRightExactBilinear_curriedTensor_of_rigid k _ fgModuleCat_nonempty_rigidCategory),
    Iso.refl _, fun X Y Z => ?_, isRelativeDeligneProduct_ofLeftAction _ ⟨inferInstance, rfl⟩⟩
  change (α_ X Y Z).hom ≫ 𝟙 _ = 𝟙 _ ≫ (α_ X Y Z).hom
  rw [Category.comp_id, Category.id_comp]

/-- A balanced functor `Vect × Vect → Vect` that vanishes at the pair of one-dimensional
spaces is not a relative Deligne tensor product of `Vect` with itself over `Vect`. -/
theorem not_isRelativeDeligneProduct_of_isZero_vect (k : Type w) [Field k]
    (B : BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k)
      (FGModuleCat.{w} k))
    (hB : IsZero ((B.functor.obj (𝟙_ (FGModuleCat.{w} k))).obj (𝟙_ (FGModuleCat.{w} k)))) :
    ¬ IsRelativeDeligneProduct k B := by
  intro h
  obtain ⟨T, e, -, -⟩ := isRelativeDeligneProduct_tensor_vect k
  have : Simple (FGModuleCat.of k k) := fgModuleCat_simple_field
  refine not_isZero_obj h T (fun hT => ?_) hB
  have h1 : IsZero (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k)) :=
    hT.of_iso ((e.app _).app _).symm
  exact Simple.not_isZero (FGModuleCat.of k k) (h1.of_iso (λ_ (𝟙_ (FGModuleCat.{w} k))).symm)

/-- There is a balanced functor `Vect × Vect → Vect` that is not a relative Deligne tensor
product: one that sends every pair of spaces to a zero object. -/
theorem exists_not_isRelativeDeligneProduct_vect (k : Type w) [Field k] :
    ∃ B : BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k)
        (FGModuleCat.{w} k),
      (∀ X Y : FGModuleCat.{w} k, IsZero ((B.functor.obj X).obj Y)) ∧
        ¬ IsRelativeDeligneProduct k B := by
  obtain ⟨T, -, -, -⟩ := isRelativeDeligneProduct_tensor_vect k
  refine ⟨T.postcomp ((Functor.const _).obj (0 : FGModuleCat.{w} k))
    (isRightExactLinear_const_of_isZero (isZero_zero _)), fun X Y => isZero_zero _, ?_⟩
  exact not_isRelativeDeligneProduct_of_isZero_vect k _ (isZero_zero _)

end unitLaws

section overVect

open scoped MonoidalLeftAction MonoidalRightAction

open TensorProduct

variable {k : Type w} [Field k]

/-- Over vector spaces the relative Deligne tensor product is the Deligne tensor product: a
balanced functor over `Vect` whose underlying functor of two variables is a Deligne tensor
product is a relative Deligne tensor product over `Vect`, when `Vect` acts on the first
category by a functor that is right exact and linear in each variable. -/
theorem of_isDeligneTensorProduct_vect {M : Type (w + 1)} [Category.{w} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction (FGModuleCat.{w} k) M] {N : Type (w + 1)}
    [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalLeftAction (FGModuleCat.{w} k) N]
    {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (B : BalancedFunctor k (FGModuleCat.{w} k) M N P)
    (h : IsDeligneTensorProduct k B.functor) : IsRelativeDeligneProduct k B := by
  refine ⟨h.abelian, fun L _ _ _ => ?_⟩
  have := h.isEquivalence L
  let Φ := postcompBilinear k L B.functor h.isRightExactBilinear
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro G G' θ θ' e
    apply Φ.map_injective
    apply ObjectProperty.hom_ext
    exact congrArg (fun t => t.natTrans) e
  · intro G G' β
    obtain ⟨θ, hθ⟩ := Φ.map_surjective
      (show Φ.obj G ⟶ Φ.obj G' from ObjectProperty.homMk β.natTrans)
    exact ⟨θ, BalancedFunctor.Hom.ext (congrArg (fun t => t.hom) hθ)⟩
  · intro F
    let Y : (rightExactBilinear k M N L).FullSubcategory := ⟨F.functor, F.isRightExactBilinear⟩
    exact ⟨Φ.objPreimage Y, ⟨BalancedFunctor.isoMk
      ((rightExactBilinear k M N L).ι.mapIso (Φ.objObjPreimageIso Y)) fun m c n =>
        FiniteModules.balancing_comm_of_natTrans hM _ F _ m c n⟩⟩

/-- Conversely, a relative Deligne tensor product over `Vect` is a Deligne tensor product of
the underlying linear categories, when `Vect` acts on both categories by functors that are
right exact and linear in each variable: every right exact bilinear functor then has exactly
one balancing, and every natural transformation is balanced. -/
theorem isDeligneTensorProduct_of_vect {M : Type (w + 1)} [Category.{w} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction (FGModuleCat.{w} k) M] {N : Type (w + 1)}
    [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalLeftAction (FGModuleCat.{w} k) N]
    {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
    (B : BalancedFunctor k (FGModuleCat.{w} k) M N P) (h : IsRelativeDeligneProduct k B) :
    IsDeligneTensorProduct k B.functor := by
  refine ⟨B.isRightExactBilinear, h.abelian, fun L _ _ _ => ?_⟩
  have := h.isEquivalence L
  let Φ := postcompBilinear k L B.functor B.isRightExactBilinear
  let Ψ := B.postcompFunctor L
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro G G' θ θ' e
    apply Ψ.map_injective
    apply BalancedFunctor.Hom.ext
    exact congrArg (fun t => t.hom) e
  · intro G G' β
    obtain ⟨θ, hθ⟩ := Ψ.map_surjective
      (show Ψ.obj G ⟶ Ψ.obj G' from
        ⟨β.hom, fun m c n =>
          FiniteModules.balancing_comm_of_natTrans hM (Ψ.obj G) (Ψ.obj G') β.hom m c n⟩)
    exact ⟨θ, ObjectProperty.hom_ext _ (congrArg (fun t => t.natTrans) hθ)⟩
  · intro Y
    let F : BalancedFunctor k (FGModuleCat.{w} k) M N L :=
      FiniteModules.vectBalancedFunctor hM hN Y.property
    exact ⟨Ψ.objPreimage F, ⟨ObjectProperty.isoMk _
      (BalancedFunctor.functorIso (Ψ.objObjPreimageIso F))⟩⟩

/-- Over vector spaces the relative Deligne tensor product is the Deligne tensor product, in
both directions: for actions of `Vect` that are right exact and linear in each variable, a
balanced functor is a relative Deligne tensor product over `Vect` exactly when its underlying
functor of two variables is a Deligne tensor product. -/
theorem iff_isDeligneTensorProduct_vect {M : Type (w + 1)} [Category.{w} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction (FGModuleCat.{w} k) M] {N : Type (w + 1)}
    [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalLeftAction (FGModuleCat.{w} k) N]
    {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
    (B : BalancedFunctor k (FGModuleCat.{w} k) M N P) :
    IsRelativeDeligneProduct k B ↔ IsDeligneTensorProduct k B.functor :=
  ⟨isDeligneTensorProduct_of_vect hM hN B, of_isDeligneTensorProduct_vect hM B⟩

attribute [local instance] FiniteModules.vectRightAction FiniteModules.vectLeftAction

/-- Existence for module categories: for finite-dimensional algebras `A` and `B` over `k`,
the finitely generated modules over `A ⊗ B` are a relative Deligne tensor product over
`Vect` of those over `A` and those over `B`, by a balanced functor that sends the pair of
regular modules to the regular module. -/
theorem exists_isRelativeDeligneProduct_fgModuleCat (k : Type w) [Field k] (A B : Type w)
    [Ring A] [Ring B] [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B] :
    ∃ F : BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} A) (FGModuleCat.{w} B)
        (FGModuleCat.{w} (A ⊗[k] B)),
      Nonempty ((F.functor.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ≅
        FGModuleCat.of (A ⊗[k] B) (A ⊗[k] B)) ∧ IsRelativeDeligneProduct k F :=
  ⟨FiniteModules.tensorBalanced k A B, ⟨FiniteModules.tensorRingIso k A B⟩,
    FiniteModules.isRelativeDeligneProduct_tensorBalanced k A B⟩

end overVect

end TensorCat.RelativeDeligneSanity
