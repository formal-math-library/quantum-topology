import Canon.Subfactor.UnitaryBimodFunctor
import Canon.Lemmas.Subfactor.EvenFrobeniusClass
import Canon.Lemmas.Subfactor.EvenPartUnitary
import Canon.Lemmas.Subfactor.InnerProductBimoduleCat
import Canon.Lemmas.Subfactor.InnerProductBimoduleFour
import Canon.Lemmas.Subfactor.SectorModel.UnitaryEnd
import Canon.Lemmas.Subfactor.UnitaryBimodEquivalenceLift
import Canon.Lemmas.Subfactor.UnitaryBimodFunctorIso
import Canon.Lemmas.TensorCat.Unitary.Resigned
import Canon.Lemmas.VonNeumann.SimpleFactor
import Canon.Subfactor.EvenPart.Sanity
import Canon.Subfactor.InnerProductBimodule.Sanity
import Canon.Subfactor.Witnesses.AlgebraicData
import Canon.Subfactor.Witnesses.FiniteDepthFusion
import Canon.Subfactor.Witnesses.SchurSemisimple
import Canon.TensorCat.UnitaryModule

/-!
# Tests of unitary monoidal equivalences onto bimodules

Examples of `Subfactor.IsUnitaryBimodFunctor`, `Subfactor.IsUnitaryBimodEquivalence` and
`Subfactor.EvenPart.UnitaryMonoidalEquivalence`: the bimodules of a class with a chosen inner
product form a monoidal category with a dagger, the adjoint, and the functor that forgets the
inner products is unitary for the chosen inner products; so is every unitary monoidal functor to
that category followed by it. When every bimodule of the class has an inner product, the
forgetful functor is a unitary monoidal equivalence onto the bimodules of the class with their
inner products. Every subfactor of finite index has in this way a unitary monoidal equivalence
onto its even part, with the bimodule `M` and its inner product `E (x⋆ y)` among its values, and
when the even part is a fusion category the source is a unitary fusion category; a hyperfinite
subfactor of index two has such an equivalence.

Properties: a unitary functor sees the dagger as positive, so a faithful one exists only from a
category with a positive dagger; unitary functors are closed under composition with unitary
monoidal functors; a functor is unitary for inner products on its values exactly when its lift
to the bimodules with inner products is a unitary monoidal functor, and it is a unitary monoidal
equivalence onto the bimodules with their inner products exactly when every bimodule has an
inner product and that lift is a unitary monoidal equivalence of monoidal categories with
daggers; unitary monoidal equivalences onto an even part are invariant under monoidal natural
isomorphisms and are carried along unitary monoidal equivalences of the sources; on a unitary
fusion category in the sense of C*-categories, a tensor equivalence onto the even part that is
unitary for inner products on its values is a unitary monoidal equivalence onto the even part,
every inner product on every even bimodule being reached by the polar decomposition of an
isomorphism; the inner products of the image of the unit object are determined; a morphism of
the source whose image is an adjoint of the image of `g` is the dagger of `g`, so the dagger of
the source is determined by the functor and the inner products; the bimodule `M` with the inner
product `E (x⋆ y)`, for the conditional expectation `E` of `M` onto `N`, is a value of every
unitary monoidal equivalence onto the even part up to an isometric isomorphism; the involution
of `N` inside `M` is the adjoint of operators, conjugate linear and definite.

Non-examples: a unitary functor does not stay unitary, for any inner products, when the dagger
of its source is re-signed by signs of the objects that differ on the unit object and on an
object that receives a morphism with non-zero image from it. The functor that forgets the inner
products is full, faithful and monoidal, and it is not unitary for such a re-signed dagger: this
happens over every algebra that is not zero and has a definite involution. For every subfactor
of finite index, the even bimodules with a chosen inner product and that re-signed dagger have
no unitary monoidal equivalence onto the even part at all. So the dagger of the source is part
of the matter: when the even part is a fusion category, and for a hyperfinite subfactor of index
two, one and the same monoidal category has a unitary monoidal equivalence onto the even part
for one dagger and none for another.

The C⋆-algebra of a subfactor: `N` inside `M` has the operator norm and the adjoint of operators
on the ring and the scalars of the subalgebra, and the inner products of a unitary monoidal
equivalence onto the even part are positive and definite: `⟨x, x⟩` is a positive operator on the
Hilbert space, and it is zero only for `x = 0`.
-/

namespace Subfactor.UnitaryBimodFunctorSanity

open CategoryTheory MonoidalCategory TensorProduct MulOpposite ModuleCat.Algebra
open TensorCat.DaggerCategory

universe v₁ u₁ v₂ u₂ u

/-! ### Bimodules with a chosen inner product -/

section Forget

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (K : ObjectProperty (BimodCatB ℂ A)) [K.IsMonoidal]

/-- The bimodules of a class `K` with a chosen inner product form a monoidal category with a
dagger, the adjoint of maps of bimodules, and the functor that forgets the inner products is
unitary for the chosen inner products. -/
theorem isUnitaryBimodFunctor_forget :
    IsUnitaryBimodFunctor (FormBimod.forget K) fun X => X.form := by
  refine ⟨fun {X Y} g y x => ?_, fun X Y x x' y y' => ?_, fun a b => ?_⟩
  · exact BimodPairing.adjoint_apply_left X.form Y.form g.hom.hom y x
  · exact BimodPairing.tensor_tmul X.form Y.form x x' y y'
  · exact BimodPairing.unit_apply a b

/-- If every bimodule of the class `K` has an inner product, the functor that forgets the inner
products, with the chosen inner products, is a unitary monoidal equivalence onto the bimodules
of `K` with their inner products: a bimodule `X` with an inner product `ψ` is the image of
`(X, ψ)`. -/
theorem isUnitaryBimodEquivalence_forget
    (h : ∀ X : BimodCatB ℂ A, K X → Nonempty (BimodPairing X.toModuleCat)) :
    IsUnitaryBimodEquivalence (FormBimod.forget K) fun X => X.form := by
  have := FormBimod.essSurj_forget K h
  have hequiv : (FormBimod.forget K).IsEquivalence := { }
  exact ⟨TensorCat.IsTensorFunctor.of_isEquivalence _, hequiv, isUnitaryBimodFunctor_forget K,
    fun X ψ => ⟨⟨X, ψ⟩, Iso.refl _, fun _ _ => rfl⟩⟩

end Forget

/-! ### Unitary functors to bimodules -/

section Generic

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]
  {U : Type u₁} [Category.{v₁} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
  [TensorCat.DaggerCategory U] {K : ObjectProperty (BimodCatB ℂ A)} [K.IsMonoidal]
  {G : U ⥤ K.FullSubcategory} [G.Monoidal] {φ : ∀ u : U, BimodPairing (G.obj u).obj.toModuleCat}

/-- A unitary functor sees the dagger as positive: over an algebra with a definite involution,
if the images of `g† ∘ g` and `k† ∘ k` add up to zero, the images of `g` and `k` are zero. -/
theorem map_eq_zero_of_map_comp_dagger_add_eq_zero [IsStarDefinite A]
    (hG : IsUnitaryBimodFunctor G φ) {u v w : U} (g : u ⟶ v) (k : u ⟶ w)
    (h : G.map (g ≫ dagger g) + G.map (k ≫ dagger k) = 0) : G.map g = 0 ∧ G.map k = 0 := by
  obtain ⟨hd, -, -⟩ := hG
  have key : ∀ x : (G.obj u).obj.toModuleCat,
      (G.map g).hom.hom x = (0 : (G.obj v).obj.toModuleCat) ∧
        (G.map k).hom.hom x = (0 : (G.obj w).obj.toModuleCat) := by
    intro x
    have h2 : φ u ((G.map (g ≫ dagger g)).hom.hom x) x +
        φ u ((G.map (k ≫ dagger k)).hom.hom x) x = 0 :=
      ((φ u).map_add_left _ _ x).symm.trans
        ((congrArg (fun f => φ u (f.hom.hom x) x) h).trans ((φ u).map_zero_left x))
    have h1 : φ v ((G.map g).hom.hom x) ((G.map g).hom.hom x) +
        φ w ((G.map k).hom.hom x) ((G.map k).hom.hom x) = 0 := by
      rw [← hd g, ← hd k]
      rw [G.map_comp, G.map_comp] at h2
      exact h2
    have h3 := BimodPairing.eq_zero_of_sum_self_eq_zero'
      (X := fun b : Bool => cond b (G.obj v).obj.toModuleCat (G.obj w).obj.toModuleCat)
      (fun b => match b with | true => φ v | false => φ w)
      (fun b => match b with
        | true => (G.map g).hom.hom x
        | false => (G.map k).hom.hom x)
      (by rw [Fintype.sum_bool]; exact h1)
    exact ⟨h3 true, h3 false⟩
  exact ⟨ObjectProperty.hom_ext _ (ModuleCat.hom_ext (M := (G.obj u).obj.toModuleCat)
      (N := (G.obj v).obj.toModuleCat) (LinearMap.ext fun x => (key x).1)),
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext (M := (G.obj u).obj.toModuleCat)
      (N := (G.obj w).obj.toModuleCat) (LinearMap.ext fun x => (key x).2))⟩

omit [StarRing A] [Preadditive U] [Linear ℂ U] [TensorCat.DaggerCategory U] in
/-- Every element of the image of the unit object under a monoidal functor to bimodules is the
image of an element of the algebra under the structure map. -/
theorem exists_ε_equiv_eq (G : U ⥤ K.FullSubcategory) [G.Monoidal]
    (z : (G.obj (𝟙_ U)).obj.toModuleCat) :
    ∃ a : A, (Functor.LaxMonoidal.ε G).hom.hom (regularBimod.equiv ℂ A a) = z := by
  obtain ⟨a, ha⟩ := (regularBimod.equiv ℂ A).surjective ((Functor.OplaxMonoidal.η G).hom.hom z)
  exact ⟨a, ha ▸ congrArg (fun f => f.hom.hom z) (Functor.Monoidal.η_ε G)⟩

/-- The inner products of the image of the unit object are determined: if `G` is unitary for
`φ` and for `ψ`, then `φ 𝟙 = ψ 𝟙`, the inner product carried from `⟨a, b⟩ = a⋆ b` by the
structure map. -/
theorem apply_unit_eq_of_isUnitaryBimodFunctor {ψ : ∀ u : U, BimodPairing (G.obj u).obj.toModuleCat}
    (hG : IsUnitaryBimodFunctor G φ) (hG' : IsUnitaryBimodFunctor G ψ)
    (z z' : (G.obj (𝟙_ U)).obj.toModuleCat) : ψ (𝟙_ U) z z' = φ (𝟙_ U) z z' := by
  obtain ⟨a, rfl⟩ := exists_ε_equiv_eq G z
  obtain ⟨b, rfl⟩ := exists_ε_equiv_eq G z'
  rw [hG.2.2, hG'.2.2]

/-- The image of the dagger is determined by the inner products: if `G` is unitary for the
inner products `φ` and `k : v ⟶ u` is a morphism whose image is an adjoint of the image of
`g : u ⟶ v`, that is `⟨G k y, x⟩ = ⟨y, G g x⟩` for all `x` and `y`, then `k` and the dagger of
`g` have the same image. -/
theorem map_eq_map_dagger_of_isUnitaryBimodFunctor (hG : IsUnitaryBimodFunctor G φ) {u v : U}
    (g : u ⟶ v) (k : v ⟶ u)
    (hk : ∀ (y : (G.obj v).obj) (x : (G.obj u).obj),
      φ u ((G.map k).hom.hom y) x = φ v y ((G.map g).hom.hom x)) :
    G.map k = G.map (dagger g) :=
  ObjectProperty.hom_ext _ (ModuleCat.hom_ext (M := (G.obj v).obj.toModuleCat)
    (N := (G.obj u).obj.toModuleCat) (LinearMap.ext fun y =>
      (φ u).ext_left fun x => (hk y x).trans (hG.1 g y x).symm))

/-- The dagger of the source matters. Let `G` be a unitary functor, over an algebra with a
definite involution, and re-sign the dagger of its source by signs `s` of the objects: the new
dagger of `f : X ⟶ Y` is `s X * s Y` times the old one. If the unit object and an object `v`
have opposite signs and a morphism `g : 𝟙 ⟶ v` has non-zero image, then `G` is not unitary for
the re-signed dagger, for any inner products: the inner products of `G v` would have to be
negative. -/
theorem not_isUnitaryBimodFunctor_resign [IsStarDefinite A] [G.Additive]
    (hG : IsUnitaryBimodFunctor G φ) (s : U → ℤˣ) {v : U} (g : 𝟙_ U ⟶ v) (hg : G.map g ≠ 0)
    (hs : s (𝟙_ U) * s v = -1) (ψ : ∀ u : U, BimodPairing (G.obj u).obj.toModuleCat) :
    ¬ @IsUnitaryBimodFunctor A _ _ _ U _ _ _ _ (TensorCat.DaggerCategory.resign inferInstance s)
      K _ G _ ψ := by
  obtain ⟨hd, -, hε⟩ := hG
  rintro ⟨hd', -, hε'⟩
  refine hg (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (M := (G.obj (𝟙_ U)).obj.toModuleCat)
    (N := (G.obj v).obj.toModuleCat) (LinearMap.ext fun x => ?_)))
  -- the two inner products of the image of the unit object are equal
  have h1 : ∀ z z' : (G.obj (𝟙_ U)).obj.toModuleCat, ψ (𝟙_ U) z z' = φ (𝟙_ U) z z' := by
    intro z z'
    obtain ⟨a, rfl⟩ := exists_ε_equiv_eq G z
    obtain ⟨b, rfl⟩ := exists_ε_equiv_eq G z'
    rw [hε, hε']
  -- the re-signed dagger of `g` is the opposite of its dagger
  have h2 : (TensorCat.DaggerCategory.resign inferInstance s).dagger g = -dagger g := by
    rw [TensorCat.DaggerCategory.resign_dagger, hs]
    simp
  have h3 : ψ v ((G.map g).hom.hom x) ((G.map g).hom.hom x) +
      φ v ((G.map g).hom.hom x) ((G.map g).hom.hom x) = 0 := by
    rw [← hd g, ← hd' g, h1, h2, G.map_neg]
    exact (((φ (𝟙_ U)).map_add_left _ _ x).symm.trans
      ((congrArg (fun z => φ (𝟙_ U) z x) (neg_add_cancel _)).trans
        ((φ (𝟙_ U)).map_zero_left x)))
  exact BimodPairing.eq_zero_of_sum_self_eq_zero'
    (X := fun _ : Bool => (G.obj v).obj.toModuleCat)
    (fun b => match b with | true => ψ v | false => φ v)
    (fun _ => (G.map g).hom.hom x)
    (by rw [Fintype.sum_bool]; exact h3) true

variable {V : Type u₂} [Category.{v₂} V] [Preadditive V] [Linear ℂ V] [MonoidalCategory V]
  [TensorCat.DaggerCategory V]

/-- A unitary monoidal functor between monoidal categories with daggers followed by a unitary
functor to bimodules is a unitary functor to bimodules, for the same inner products. -/
theorem isUnitaryBimodFunctor_comp (F : V ⥤ U) [F.Monoidal]
    (hF : TensorCat.IsUnitaryMonoidalFunctor F) (hG : IsUnitaryBimodFunctor G φ) :
    IsUnitaryBimodFunctor (F ⋙ G) fun v => φ (F.obj v) := by
  obtain ⟨hd, hμ, hε⟩ := hG
  obtain ⟨hFd, hFμ, hFε⟩ := hF
  -- `G` sends a morphism `m` with `m† ∘ m = 𝟙` to an isometry
  have hiso : ∀ {a b : U} (m : a ⟶ b), m ≫ dagger m = 𝟙 a →
      ∀ s t : (G.obj a).obj.toModuleCat,
        φ b ((G.map m).hom.hom s) ((G.map m).hom.hom t) = φ a s t := by
    intro a b m hm s t
    rw [← hd m]
    have h1 : (G.map (dagger m)).hom.hom ((G.map m).hom.hom s) = s := by
      have h2 := congrArg (fun f => f.hom.hom s) (G.map_comp m (dagger m))
      rw [hm, G.map_id] at h2
      exact h2.symm
    rw [h1]
  refine ⟨fun {v w} g y x => ?_, fun v w x x' y y' => ?_, fun a b => ?_⟩
  · have h1 := hd (F.map g) y x
    rw [← hFd g] at h1
    exact h1
  · rw [Functor.LaxMonoidal.comp_μ]
    exact (hiso (Functor.LaxMonoidal.μ F v w)
      (by rw [hFμ]; exact Functor.Monoidal.μ_δ F v w) _ _).trans (hμ _ _ x x' y y')
  · rw [Functor.LaxMonoidal.comp_ε]
    exact (hiso (Functor.LaxMonoidal.ε F)
      (by rw [hFε]; exact Functor.Monoidal.ε_η F) _ _).trans (hε a b)

/-- A unitary monoidal functor to the bimodules of a class `K` with a chosen inner product,
followed by the functor that forgets the inner products, is a unitary functor to the bimodules
of `K` for the inner products of its values. -/
theorem isUnitaryBimodFunctor_comp_forget [StarModule ℂ A] (Ψ : V ⥤ FormBimod K) [Ψ.Monoidal]
    (hΨ : TensorCat.IsUnitaryMonoidalFunctor Ψ) :
    IsUnitaryBimodFunctor (Ψ ⋙ FormBimod.forget K) fun v => (Ψ.obj v).form :=
  isUnitaryBimodFunctor_comp Ψ hΨ (isUnitaryBimodFunctor_forget K)

/-- A unitary monoidal equivalence between monoidal categories with daggers followed by a
unitary monoidal equivalence onto the bimodules of a class `K` with their inner products is a
unitary monoidal equivalence onto the bimodules of `K` with their inner products, for the same
inner products. -/
theorem isUnitaryBimodEquivalence_comp (F : V ⥤ U) [F.Monoidal]
    (hF : TensorCat.IsUnitaryMonoidalEquivalence F) (hG : IsUnitaryBimodEquivalence G φ) :
    IsUnitaryBimodEquivalence (F ⋙ G) fun v => φ (F.obj v) := by
  obtain ⟨hT, hE, hU, hS⟩ := hG
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, hFU, hFS⟩ := hF
  have := hT.additive
  have := hT.linear
  have : F.EssSurj := ⟨fun u => by
    obtain ⟨v, w, -⟩ := hFS u
    exact ⟨v, ⟨w⟩⟩⟩
  have : F.IsEquivalence := { }
  have hE' : (F ⋙ G).IsEquivalence := inferInstance
  refine ⟨TensorCat.IsTensorFunctor.of_isEquivalence _, hE',
    isUnitaryBimodFunctor_comp F hFU hU, fun X ψ => ?_⟩
  obtain ⟨u, i, hi⟩ := hS X ψ
  obtain ⟨v, w, hw⟩ := hFS u
  refine ⟨v, G.mapIso w ≪≫ i, fun x y => ?_⟩
  -- `G` sends the unitary isomorphism `w : F v ≅ u` to an isometry
  have h1 := hU.1 w.hom ((G.map w.hom).hom.hom x) y
  have h2 : (G.map (dagger w.hom)).hom.hom ((G.map w.hom).hom.hom x) = x := by
    have h3 := congrArg (fun f => f.hom.hom x) (G.map_comp w.hom (dagger w.hom))
    rw [hw, w.hom_inv_id, G.map_id] at h3
    rw [hw]
    exact h3.symm
  rw [h2] at h1
  exact (hi _ _).trans h1.symm

end Generic


/-! ### A monoidal functor that is not unitary -/

section Resign

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (K : ObjectProperty (BimodCatB ℂ A)) [K.IsMonoidal]

/-- **Not every monoidal functor from a category with a dagger is unitary, even a full and
faithful one.** Over an algebra `A ≠ 0` with a definite conjugate linear involution, the
bimodules of a class `K` with a chosen inner product have daggers for which the functor that
forgets the inner products is not unitary, for any inner products on its values: the adjoint
re-signed by a sign `s` of the objects. Here `s` is `-1` at the bimodule `A` with the inner
product `4 a⋆ b` and `1` at all other objects; the identity of `A` is a non-zero map to it from
the unit object, the bimodule `A` with the inner product `a⋆ b`, whose sign is `1`. -/
theorem exists_not_isUnitaryBimodFunctor_forget_resign [IsStarDefinite A] [Nontrivial A] :
    ∃ s : FormBimod K → ℤˣ, ∀ ψ : ∀ X : FormBimod K, BimodPairing X.obj.obj.toModuleCat,
      ¬ @IsUnitaryBimodFunctor A _ _ _ (FormBimod K) _ _ _ _
        (TensorCat.DaggerCategory.resign inferInstance s) K _ (FormBimod.forget K) _ ψ := by
  classical
  refine ⟨fun X => if X = FormBimod.unitFour K then -1 else 1, fun ψ =>
    not_isUnitaryBimodFunctor_resign (isUnitaryBimodFunctor_forget K) _ (FormBimod.toFour K)
      (FormBimod.forget_map_toFour_ne_zero K) ?_ ψ⟩
  rw [if_neg (FormBimod.tensorUnit_ne_unitFour K), if_pos rfl, one_mul]

/-- **A dagger for which no faithful monoidal functor to bimodules is unitary.** Over an algebra
`A ≠ 0` with a definite conjugate linear involution, re-sign the adjoint of the bimodules of a
class `K` with a chosen inner product by `-1` at the bimodule `A` with the inner product
`4 a⋆ b` and by `1` at all other objects. For the identity `g` of `A` from the unit object to
that object, `g ≫ g† + (2 • 𝟙) ≫ (2 • 𝟙)† = 0` for the re-signed dagger, so that no faithful
additive monoidal functor to the bimodules of `K` is unitary for it, for any inner products. -/
theorem exists_resign_forall_not_isUnitaryBimodFunctor [IsStarDefinite A] [Nontrivial A] :
    ∃ s : FormBimod K → ℤˣ, ∀ (G : FormBimod K ⥤ K.FullSubcategory) [G.Monoidal] [G.Additive]
      [G.Faithful] (ψ : ∀ X : FormBimod K, BimodPairing (G.obj X).obj.toModuleCat),
      ¬ @IsUnitaryBimodFunctor A _ _ _ (FormBimod K) _ _ _ _
        (TensorCat.DaggerCategory.resign inferInstance s) K _ G _ ψ := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : FormBimod K → ℤˣ,
      s = fun X => if X = FormBimod.unitFour K then -1 else 1 := ⟨_, rfl⟩
  have h1 : s (𝟙_ (FormBimod K)) = 1 := by
    rw [hs]
    exact if_neg (FormBimod.tensorUnit_ne_unitFour K)
  have h2 : s (FormBimod.unitFour K) = -1 := by
    rw [hs]
    exact if_pos rfl
  refine ⟨s, fun G _ _ _ ψ hψ => FormBimod.toFour_ne_zero K ?_⟩
  have hsum : FormBimod.toFour K ≫
      (TensorCat.DaggerCategory.resign inferInstance s).dagger (FormBimod.toFour K) +
      ((2 : ℂ) • 𝟙 (𝟙_ (FormBimod K))) ≫
        (TensorCat.DaggerCategory.resign inferInstance s).dagger
          ((2 : ℂ) • 𝟙 (𝟙_ (FormBimod K))) = 0 := by
    rw [TensorCat.DaggerCategory.resign_dagger, TensorCat.DaggerCategory.resign_dagger, h1, h2,
      FormBimod.dagger_toFour, map_smulₛₗ, map_ofNat, TensorCat.DaggerCategory.dagger_id]
    simp only [Linear.comp_smul, FormBimod.toFour_comp_fromFour, Category.comp_id,
      smul_smul]
    rw [← add_smul]
    norm_num
  have h3 := (@map_eq_zero_of_map_comp_dagger_add_eq_zero A _ _ _ (FormBimod K) _ _ _ _
    (TensorCat.DaggerCategory.resign inferInstance s) K _ G _ ψ _ hψ _ _ _
    (FormBimod.toFour K) ((2 : ℂ) • 𝟙 (𝟙_ (FormBimod K)))
    (by rw [← G.map_add, hsum, G.map_zero])).1
  exact G.map_injective (h3.trans (G.map_zero _ _).symm)

end Resign

/-! ### Unitary functors and unitary monoidal functors -/

section Recovery

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  {U : Type u₁} [Category.{v₁} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
  [TensorCat.DaggerCategory U] {K : ObjectProperty (BimodCatB ℂ A)} [K.IsMonoidal]

/-- **The unitary functors to bimodules are the unitary monoidal functors to the bimodules with
inner products.** A monoidal functor `G` from a monoidal category with a dagger to the bimodules
of a class `K` is unitary for inner products `φ` on its values if and only if its lift by `φ` to
the bimodules of `K` with a chosen inner product, whose dagger is the adjoint, is a unitary
monoidal functor in the sense of monoidal categories with daggers. -/
theorem isUnitaryBimodFunctor_iff_isUnitaryMonoidalFunctor_lift (G : U ⥤ K.FullSubcategory)
    [G.Monoidal] (φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat) :
    IsUnitaryBimodFunctor G φ ↔ TensorCat.IsUnitaryMonoidalFunctor
      (FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ) :=
  Subfactor.isUnitaryBimodFunctor_iff_isUnitaryMonoidalFunctor_lift G φ

/-- A monoidal functor `G` from a monoidal category with a dagger to the bimodules of a class
`K` is unitary for some inner products on its values if and only if there are a unitary
monoidal functor `Ψ`, in the sense of monoidal categories with daggers, to the bimodules of `K`
with a chosen inner product, whose dagger is the adjoint, and a monoidal natural isomorphism
from `Ψ` followed by the functor that forgets the inner products to `G`. -/
theorem exists_isUnitaryBimodFunctor_iff_exists_isUnitaryMonoidalFunctor
    (G : U ⥤ K.FullSubcategory) [G.Monoidal] :
    (∃ φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat, IsUnitaryBimodFunctor G φ) ↔
      ∃ (Ψ : U ⥤ FormBimod K) (_ : Ψ.Monoidal), TensorCat.IsUnitaryMonoidalFunctor Ψ ∧
        ∃ e : Ψ ⋙ FormBimod.forget K ≅ G, NatTrans.IsMonoidal e.hom :=
  Subfactor.exists_isUnitaryBimodFunctor_iff_exists_isUnitaryMonoidalFunctor G

/-- **The unitary monoidal equivalences onto bimodules are the unitary monoidal equivalences
with the bimodules with inner products.** A monoidal functor `G` from a monoidal category with a
dagger to the bimodules of a class `K`, with inner products `φ` on its values, is a unitary
monoidal equivalence onto the bimodules of `K` with their inner products if and only if every
bimodule of `K` has an inner product and the lift of `G` by `φ` to the bimodules of `K` with a
chosen inner product, whose dagger is the adjoint, is a unitary monoidal equivalence in the
sense of monoidal categories with daggers: a full tensor functor that is unitary monoidal and
reaches every object up to a unitary isomorphism. -/
theorem isUnitaryBimodEquivalence_iff_isUnitaryMonoidalEquivalence_lift
    (G : U ⥤ K.FullSubcategory) [G.Monoidal] (φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat) :
    IsUnitaryBimodEquivalence G φ ↔
      (∀ X : K.FullSubcategory, Nonempty (BimodPairing X.obj.toModuleCat)) ∧
        TensorCat.IsUnitaryMonoidalEquivalence
          (FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ) :=
  Subfactor.isUnitaryBimodEquivalence_iff_isUnitaryMonoidalEquivalence_lift G φ

/-- **On a unitary fusion category, a unitary tensor equivalence onto bimodules reaches every
inner product.** Let `U` be a unitary fusion category in the sense of C*-categories and `A` an
algebra with a definite involution. A monoidal functor `G` from `U` to the bimodules of a class
`K` that is a tensor functor, an equivalence of categories and unitary for inner products `φ` on
its values is a unitary monoidal equivalence onto the bimodules of `K` with their inner
products: every bimodule of `K` with every inner product is isometrically isomorphic to a value
of `G`, by the polar decomposition of an isomorphism. -/
theorem isUnitaryBimodEquivalence_of_isCStarFusion [IsStarDefinite A] [TensorCat.IsFusion ℂ U]
    [TensorCat.IsCStarFusion U] (G : U ⥤ K.FullSubcategory) [G.Monoidal]
    (φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat) (hT : TensorCat.IsTensorFunctor ℂ G)
    (hE : G.IsEquivalence) (hU : IsUnitaryBimodFunctor G φ) : IsUnitaryBimodEquivalence G φ := by
  have := hT.additive
  have := hT.linear
  refine ⟨hT, hE, hU, fun X ψ => ?_⟩
  obtain ⟨L, hL⟩ := (FormBimod.exists_unitaryLift_form_eq_iff K (G ⋙ K.ι)
    (fun u => (G.obj u).property) φ).2
    ((isUnitaryBimodFunctor_iff_isUnitaryMonoidalFunctor_lift G φ).1 hU)
  subst hL
  obtain ⟨i, hi⟩ := L.exists_iso_lift_isometry K (G ⋙ K.ι) (fun u => (G.obj u).property) X ψ
    (K.ι.mapIso (G.objObjPreimageIso X))
  exact ⟨G.objPreimage X, i, hi⟩

end Recovery

/-! ### Inclusions of algebras with a conditional expectation -/

section Inclusion

variable {B : Type u} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B] [IsStarDefinite B]
  {N : Subalgebra ℂ B}

/-- Let `B` be a complex algebra with a definite conjugate linear involution, `N` a subalgebra
closed under it, `E : B → N` a map of right modules over `N` that commutes with the involution,
and `b` a finite family with `x = ∑ b j * E ((b j)⋆ * x)` for all `x`. If the even bimodules of
`N` in `B` form a fusion category, every even bimodule has an inner product with values in `N`
and a finite frame, for the involution of `N` restricted from `B`: the bimodule `B` has the
inner product `E (x⋆ y)`, and tensor products, finite direct sums and direct summands inherit
inner products. -/
theorem nonempty_bimodForm_of_isEvenBimodule (hN : ∀ a ∈ N, star a ∈ N)
    {E : B →ₗ[ℂ] B} (hEN : ∀ x, E x ∈ N)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) (hEstar : ∀ x, E (star x) = star (E x))
    {ι : Type} [Fintype ι] (b : ι → B) (hb : ∀ x, ∑ j, b j * E (star (b j) * x) = x)
    [TensorCat.IsFusion ℂ (EvenBimod N)] (X : BimodCatB ℂ N) (hX : IsEvenBimodule N X) :
    Nonempty (@BimodPairing _ _ _ (starRingOfStarMem N hN) X.toModuleCat) := by
  let _ := starRingOfStarMem N hN
  have := starModule_of_starMem N hN
  have := isStarDefinite_of_starMem N hN
  have hMform := nonempty_bimodForm_inclusionBimodule N hN hEN hEr hEstar b hb
  have hF : TensorCat.IsFusion ℂ (IsEvenBimodule N).FullSubcategory :=
    ‹TensorCat.IsFusion ℂ (EvenBimod N)›
  have hEnd : ∀ Y : BimodCatB ℂ N, IsEvenBimodule N Y → Module.Finite ℂ (Y ⟶ Y) := by
    intro Y hY
    have h1 : Module.Finite ℂ ((⟨Y, hY⟩ : (IsEvenBimodule N).FullSubcategory) ⟶ ⟨Y, hY⟩) :=
      TensorCat.IsLocallyFinite.finite_hom _ _
    exact h1.equiv InducedCategory.homLinearEquiv
  exact IsEvenBimodule.nonempty_bimodForm hMform hEnd hX

/-- Let `B` be a complex algebra with a definite conjugate linear involution, `N` a subalgebra
closed under it, `E : B → N` a map of right modules over `N` that commutes with the involution,
and `b` a finite family with `x = ∑ b j * E ((b j)⋆ * x)` for all `x`. If the even bimodules of
`N` in `B` form a fusion category, there are a unitary fusion category `U`, a monoidal functor
from `U` to the even bimodules and inner products on its values that form a unitary monoidal
equivalence onto the even bimodules with their inner products, for the involution of `N`
restricted from `B`: the even bimodules with a chosen inner product, and the functor that
forgets it. -/
theorem exists_isUnitaryBimodEquivalence_evenBimod (hN : ∀ a ∈ N, star a ∈ N)
    {E : B →ₗ[ℂ] B} (hEN : ∀ x, E x ∈ N)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) (hEstar : ∀ x, E (star x) = star (E x))
    {ι : Type} [Fintype ι] (b : ι → B) (hb : ∀ x, ∑ j, b j * E (star (b j) * x) = x)
    [TensorCat.IsFusion ℂ (EvenBimod N)] :
    ∃ (U : Type (u + 1)) (_ : Category.{u} U) (_ : Preadditive U) (_ : Linear ℂ U)
      (_ : MonoidalCategory U) (_ : TensorCat.IsFusion ℂ U) (_ : TensorCat.DaggerCategory U)
      (_ : TensorCat.IsUnitaryFusion U) (G : U ⥤ (IsEvenBimodule N).FullSubcategory)
      (_ : G.Monoidal)
      (φ : ∀ u : U, @BimodPairing _ _ _ (starRingOfStarMem N hN) (G.obj u).obj.toModuleCat),
        @IsUnitaryBimodEquivalence _ _ _ (starRingOfStarMem N hN) U _ _ _ _ _ (IsEvenBimodule N)
          _ G _ φ := by
  let _ := starRingOfStarMem N hN
  have := starModule_of_starMem N hN
  have := isStarDefinite_of_starMem N hN
  have hform := nonempty_bimodForm_of_isEvenBimodule hN hEN hEr hEstar b hb
  have hF : TensorCat.IsFusion ℂ (IsEvenBimodule N).FullSubcategory :=
    ‹TensorCat.IsFusion ℂ (EvenBimod N)›
  have hFU : TensorCat.IsFusion ℂ (FormBimod (IsEvenBimodule N)) :=
    (FormBimod.isTensorEquivalent (IsEvenBimodule N) hform).symm.isFusion
  exact ⟨FormBimod (IsEvenBimodule N), inferInstance, inferInstance, inferInstance,
    inferInstance, hFU, inferInstance, FormBimod.isUnitaryFusion _, FormBimod.forget _,
    inferInstance, fun X => X.form, isUnitaryBimodEquivalence_forget _ hform⟩

/-- Let `B`, `N`, `E` and `b` be as in `exists_isUnitaryBimodEquivalence_evenBimod`. It is enough
that every even bimodule has finite-dimensional endomorphisms: then there are a monoidal category
`U` with a dagger, a monoidal functor from `U` to the even bimodules and inner products on its
values that form a unitary monoidal equivalence onto the even bimodules with their inner
products. -/
theorem exists_isUnitaryBimodEquivalence_of_finite (hN : ∀ a ∈ N, star a ∈ N)
    {E : B →ₗ[ℂ] B} (hEN : ∀ x, E x ∈ N)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) (hEstar : ∀ x, E (star x) = star (E x))
    {ι : Type} [Fintype ι] (b : ι → B) (hb : ∀ x, ∑ j, b j * E (star (b j) * x) = x)
    (hEnd : ∀ Y : BimodCatB ℂ N, IsEvenBimodule N Y → Module.Finite ℂ (Y ⟶ Y)) :
    ∃ (U : Type (u + 1)) (_ : Category.{u} U) (_ : Preadditive U) (_ : Linear ℂ U)
      (_ : MonoidalCategory U) (_ : TensorCat.DaggerCategory U)
      (G : U ⥤ (IsEvenBimodule N).FullSubcategory) (_ : G.Monoidal)
      (φ : ∀ u : U, @BimodPairing _ _ _ (starRingOfStarMem N hN) (G.obj u).obj.toModuleCat),
        @IsUnitaryBimodEquivalence _ _ _ (starRingOfStarMem N hN) U _ _ _ _ _ (IsEvenBimodule N)
          _ G _ φ := by
  let _ := starRingOfStarMem N hN
  have := starModule_of_starMem N hN
  have := isStarDefinite_of_starMem N hN
  have hM := nonempty_bimodForm_inclusionBimodule N hN hEN hEr hEstar b hb
  exact ⟨FormBimod (IsEvenBimodule N), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, FormBimod.forget _, inferInstance, fun X => X.form,
    isUnitaryBimodEquivalence_forget _ fun _ hX => hX.nonempty_bimodForm hM hEnd⟩

/-- **The dagger of the source is part of a unitary monoidal equivalence.** Under the hypotheses
of `exists_isUnitaryBimodEquivalence_evenBimod`, with `N ≠ 0`, there are a monoidal category `U`
with a dagger and signs `s` of its objects such that `U` has a unitary monoidal equivalence onto
the even bimodules with their inner products, and `U` with its dagger re-signed by `s`
(`TensorCat.Resigned U s`: the adjoint of `f : X ⟶ Y` becomes `(s X * s Y) • f†`) has none,
whatever the functor and the inner products: `U` is the category of the even bimodules with a
chosen inner product, and `s` is `-1` at the bimodule `N` with the inner product `4 a⋆ b` and
`1` at all other objects. -/
theorem exists_isUnitaryBimodEquivalence_and_forall_not_resigned [Nontrivial N]
    (hN : ∀ a ∈ N, star a ∈ N) {E : B →ₗ[ℂ] B} (hEN : ∀ x, E x ∈ N)
    (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) (hEstar : ∀ x, E (star x) = star (E x))
    {ι : Type} [Fintype ι] (b : ι → B) (hb : ∀ x, ∑ j, b j * E (star (b j) * x) = x)
    [TensorCat.IsFusion ℂ (EvenBimod N)] :
    ∃ (U : Type (u + 1)) (_ : Category.{u} U) (_ : Preadditive U) (_ : Linear ℂ U)
      (_ : MonoidalCategory U) (_ : TensorCat.DaggerCategory U) (s : U → ℤˣ),
      (∃ (G : U ⥤ (IsEvenBimodule N).FullSubcategory) (_ : G.Monoidal)
        (φ : ∀ u : U, @BimodPairing _ _ _ (starRingOfStarMem N hN) (G.obj u).obj.toModuleCat),
          @IsUnitaryBimodEquivalence _ _ _ (starRingOfStarMem N hN) U _ _ _ _ _ (IsEvenBimodule N)
            _ G _ φ) ∧
      ∀ (G : TensorCat.Resigned U s ⥤ (IsEvenBimodule N).FullSubcategory) (_ : G.Monoidal)
        (φ : ∀ u : TensorCat.Resigned U s,
          @BimodPairing _ _ _ (starRingOfStarMem N hN) (G.obj u).obj.toModuleCat),
          ¬ @IsUnitaryBimodEquivalence _ _ _ (starRingOfStarMem N hN) (TensorCat.Resigned U s)
            _ _ _ _ _ (IsEvenBimodule N) _ G _ φ := by
  let _ := starRingOfStarMem N hN
  have := starModule_of_starMem N hN
  have := isStarDefinite_of_starMem N hN
  have hform := nonempty_bimodForm_of_isEvenBimodule hN hEN hEr hEstar b hb
  obtain ⟨s, hs⟩ := exists_resign_forall_not_isUnitaryBimodFunctor (IsEvenBimodule N)
  exact ⟨FormBimod (IsEvenBimodule N), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, s,
    ⟨FormBimod.forget _, inferInstance, fun X => X.form,
      isUnitaryBimodEquivalence_forget _ hform⟩,
    fun G hGm φ hG => @hs G hGm hG.1.1 hG.1.2.2.1 φ hG.2.2.1⟩

end Inclusion

/-! ### Subfactors -/

section Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N M : VonNeumannAlgebra H)

/-- The involution of `N` inside `M` is the adjoint of operators. -/
theorem coe_star_comapStarRing (a : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) :
    ((((comapStarRing N M).star a : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) :
      M.toSubalgebra) : H →L[ℂ] H) =
      ContinuousLinearMap.adjoint ((a : M.toSubalgebra) : H →L[ℂ] H) :=
  rfl

/-- The involution of `N` inside `M` is the restriction of the involution of the algebra `M`,
which is the restriction of the adjoint. -/
theorem comapStarRing_eq_starRingOfStarMem :
    comapStarRing N M =
      @starRingOfStarMem _ _ _
        (starRingOfStarMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha))
        (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (star_mem_comap N M) :=
  rfl

/-- **The even part of a subfactor is the target of a unitary monoidal equivalence.** For
factors `N ≤ M` of type II₁ with `[M : N] < ∞` whose even part is a fusion category, there are a
unitary fusion category `U` and a unitary monoidal equivalence of `U` onto the even part: `U` is
the category of the even bimodules with a chosen inner product with values in `N`, the functor
forgets the inner products, and the inner products of its values are the chosen ones. -/
theorem nonempty_unitaryMonoidalEquivalence_evenPart (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    [TensorCat.IsFusion ℂ (EvenPart N M hN hM hNM hfin)] :
    ∃ (U : Type (u + 1)) (_ : Category.{u} U) (_ : Preadditive U) (_ : Linear ℂ U)
      (_ : MonoidalCategory U) (_ : TensorCat.IsFusion ℂ U) (_ : TensorCat.DaggerCategory U)
      (_ : TensorCat.IsUnitaryFusion U),
      Nonempty (EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) := by
  obtain ⟨τ, E₀, n, b₀, r, -, -, hE₀star, -, -, -, E, b, bs, tr, hE, hbc, hbsc, -, hEN, -, hEr,
    hb, -, -, -, -⟩ := exists_algebraic_data N M hN hM hNM hfin
  let _ : StarRing ↥M.toSubalgebra :=
    starRingOfStarMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have : StarModule ℂ ↥M.toSubalgebra :=
    starModule_of_starMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have : IsStarDefinite (H →L[ℂ] H) := isStarDefinite_continuousLinearMap
  have : IsStarDefinite ↥M.toSubalgebra :=
    isStarDefinite_of_starMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have hF : TensorCat.IsFusion ℂ
      (EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) :=
    ‹TensorCat.IsFusion ℂ (EvenPart N M hN hM hNM hfin)›
  have hEstar : ∀ x : ↥M.toSubalgebra, E (star x) = star (E x) := fun x =>
    Subtype.ext ((hE (star x)).trans ((hE₀star x x.2).trans (congrArg star (hE x).symm)))
  have hbs : ∀ j, bs j = star (b j) := fun j =>
    Subtype.ext ((hbsc j).trans (congrArg star (hbc j).symm))
  obtain ⟨U, i1, i2, i3, i4, i5, i6, i7, G, hGm, φ, hG⟩ :=
    exists_isUnitaryBimodEquivalence_evenBimod (star_mem_comap N M) hEN hEr hEstar b
      (fun x => by simpa only [hbs] using hb x)
  exact ⟨U, i1, i2, i3, i4, i5, i6, i7,
    ⟨{ functor := G, monoidal := hGm, form := φ, isUnitaryBimodEquivalence := hG }⟩⟩

/-- The adjoint of operators is a definite involution of `N` inside `M`: a finite sum of
elements `a⋆ a` vanishes only when every `a` vanishes. -/
theorem isStarDefinite_comapStarRing :
    @IsStarDefinite (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) _
      (comapStarRing N M).toStar := by
  let _ : StarRing ↥M.toSubalgebra :=
    starRingOfStarMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have : IsStarDefinite (H →L[ℂ] H) := isStarDefinite_continuousLinearMap
  have : IsStarDefinite ↥M.toSubalgebra :=
    isStarDefinite_of_starMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  exact isStarDefinite_of_starMem _ (star_mem_comap N M)

/-- The adjoint of operators is a conjugate linear involution of `N` inside `M`. -/
theorem starModule_comapStarRing :
    @StarModule ℂ (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) _
      (comapStarRing N M).toStar _ :=
  @StarModule.mk ℂ (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) _
    (comapStarRing N M).toStar _
    (fun c a => Subtype.ext (Subtype.ext (star_smul c ((a : M.toSubalgebra) : H →L[ℂ] H))))

/-- For factors `N ≤ M` of type II₁ with `[M : N] < ∞`, every even bimodule has an inner product with
values in `N`. -/
theorem nonempty_bimodForm_evenPart (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    (X : BimodCatB ℂ (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))
    (hX : IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) X) :
    Nonempty (@BimodPairing _ _ _ (comapStarRing N M) X.toModuleCat) := by
  obtain ⟨-, -, φ, -⟩ := InnerProductBimoduleSanity.exists_bimodForm_subfactor N M hN hM hNM hfin
  exact @IsEvenBimodule.nonempty_bimodForm _ _ _ _ (comapStarRing N M)
    (isStarDefinite_comapStarRing N M) ⟨φ⟩
    (fun _ hY => hY.finite_hom (isSchurSemisimple_tensorPowerSucc N M hN hM hNM hfin).1 hY) _ hX

section Forget

attribute [local instance] comapStarRing starModule_comapStarRing

/-- **Example: the bimodules that `M` generates, with their inner products.** For factors `N ≤ M` of
type II₁ with `[M : N] < ∞`, the even bimodules with an inner product with values in `N`, all maps
of bimodules and their adjoints form a monoidal category with a dagger. The functor that forgets the
inner products is a unitary monoidal equivalence of it onto the even part, of finite depth or
not. -/
noncomputable def forgetEquivalence (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) : EvenPart.UnitaryMonoidalEquivalence
      (FormBimod (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)))
      N M hN hM hNM hfin where
  functor := FormBimod.forget (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))
  monoidal := (inferInstance : (FormBimod.forget
    (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))).Monoidal)
  form := FormBimod.form
  isUnitaryBimodEquivalence := isUnitaryBimodEquivalence_forget
    (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))
    (nonempty_bimodForm_evenPart N M hN hM hNM hfin)

/-- **The inner product `E (x⋆ y)` on `M`.** One of these bimodules is `M` with the inner product
`E (x⋆ y)`, for the conditional expectation `E` of `M` onto `N` that preserves the trace `τ` of
`M`. -/
theorem exists_form_forgetEquivalence (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (τ : (H →L[ℂ] H) → ℂ) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
      (φ : @BimodForm _ (comapCStarAlgebra N M)
        (inclusionBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)).toModuleCat),
      IsConditionalExpectation N M τ E ∧ ∀ x y : ↥M.toSubalgebra,
        ((((forgetEquivalence N M hN hM hNM hfin).form
          ⟨⟨inclusionBimodule _, isEvenBimodule_inclusionBimodule _⟩, φ⟩
          (inclusionBimodule.equiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) x)
          (inclusionBimodule.equiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) y) :
            ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) : ↥M.toSubalgebra) :
              H →L[ℂ] H) = E (star (x : H →L[ℂ] H) * (y : H →L[ℂ] H)) :=
  InnerProductBimoduleSanity.exists_bimodForm_subfactor N M hN hM hNM hfin

end Forget

/-- **Every subfactor of finite index has a full and faithful unitary functor to its even
part.** For factors `N ≤ M` of type II₁ with `[M : N] < ∞` there are a monoidal category `U`
with a dagger, a monoidal functor from `U` to the even part that is full and faithful, and inner
products on its values for which it is unitary, with the bimodule `M` among its values: `U` is
the category of the even bimodules with a chosen inner product with values in `N`, its dagger is
the adjoint, and the functor forgets the inner products. No hypothesis on the even part is
needed. -/
theorem exists_isUnitaryBimodFunctor_full_faithful (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (U : Type (u + 1)) (_ : Category.{u} U) (_ : Preadditive U) (_ : Linear ℂ U)
      (_ : MonoidalCategory U) (_ : TensorCat.DaggerCategory U)
      (G : U ⥤ EvenPart N M hN hM hNM hfin) (hG : G.Monoidal)
      (φ : ∀ u : U, @BimodPairing _ _ _ (comapStarRing N M) (G.obj u).obj.toModuleCat),
      G.Full ∧ G.Faithful ∧
        @IsUnitaryBimodFunctor _ _ _ (comapStarRing N M) U _ _ _ _ _
          (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) _ G hG φ ∧
        ∃ m : U, (G.obj m).obj =
          inclusionBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) := by
  obtain ⟨τ, E₀, n, b₀, r, -, -, hE₀star, -, -, -, E, b, bs, tr, hE, hbc, hbsc, -, hEN, -, hEr,
    hb, -, -, -, -⟩ := exists_algebraic_data N M hN hM hNM hfin
  let _ : StarRing ↥M.toSubalgebra :=
    starRingOfStarMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have : StarModule ℂ ↥M.toSubalgebra :=
    starModule_of_starMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have hEstar : ∀ x : ↥M.toSubalgebra, E (star x) = star (E x) := fun x =>
    Subtype.ext ((hE (star x)).trans ((hE₀star x x.2).trans (congrArg star (hE x).symm)))
  have hbs : ∀ j, bs j = star (b j) := fun j =>
    Subtype.ext ((hbsc j).trans (congrArg star (hbc j).symm))
  let _ := starRingOfStarMem (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    (star_mem_comap N M)
  have := starModule_of_starMem (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    (star_mem_comap N M)
  obtain ⟨φM⟩ := nonempty_bimodForm_inclusionBimodule
    (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (star_mem_comap N M) hEN hEr hEstar b
    (fun x => by simpa only [hbs] using hb x)
  exact ⟨FormBimod (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    FormBimod.forget _,
    (inferInstance : (FormBimod.forget
      (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))).Monoidal),
    fun X => X.form,
    (inferInstance : (FormBimod.forget
      (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))).Full),
    (inferInstance : (FormBimod.forget
      (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))).Faithful),
    isUnitaryBimodFunctor_forget _,
    ⟨⟨inclusionBimodule _, isEvenBimodule_inclusionBimodule _⟩, φM⟩, rfl⟩

variable {N M} {hN : N.IsIIOneFactor} {hM : M.IsIIOneFactor} {hNM : N ≤ M}
  {hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤}
  {U : Type u₁} [Category.{v₁} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
  [TensorCat.DaggerCategory U]

/-- A unitary monoidal equivalence onto the even part of a subfactor is a tensor functor and an
equivalence of categories, so that `U` and the even part are tensor equivalent. -/
theorem isTensorEquivalent_of_unitaryMonoidalEquivalence
    (E : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) :
    TensorCat.IsTensorEquivalent ℂ U (EvenPart N M hN hM hNM hfin) :=
  ⟨E.functor, E.monoidal, E.isUnitaryBimodEquivalence.1, E.isUnitaryBimodEquivalence.2.1⟩

/-- The equivalence of categories given by a unitary monoidal equivalence onto the even part of
a subfactor has the functor of the unitary monoidal equivalence as its functor. -/
theorem asEquivalence_functor (E : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) :
    (@Functor.asEquivalence _ _ _ _ E.functor E.isUnitaryBimodEquivalence.2.1).functor =
      E.functor :=
  rfl

/-- A unitary monoidal equivalence onto the even part of a subfactor sees the dagger as
positive: if `g† ∘ g + k† ∘ k = 0` then `g = 0` and `k = 0`. A monoidal category with a dagger
that is not positive in this sense has no unitary monoidal equivalence onto an even part. -/
theorem eq_zero_of_unitaryMonoidalEquivalence
    (E : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) {u v w : U} (g : u ⟶ v)
    (k : u ⟶ w) (h : g ≫ dagger g + k ≫ dagger k = 0) : g = 0 ∧ k = 0 := by
  have hadd : E.functor.Additive := E.isUnitaryBimodEquivalence.1.1
  have hfaith : E.functor.Faithful := E.isUnitaryBimodEquivalence.1.2.2.1
  have h' : E.functor.map (g ≫ dagger g) + E.functor.map (k ≫ dagger k) = 0 := by
    rw [← E.functor.map_add, h, E.functor.map_zero]
  have h2 := @map_eq_zero_of_map_comp_dagger_add_eq_zero _ _ _ (comapStarRing N M) U _ _ _ _ _
    (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) _ E.functor E.monoidal
    E.form (isStarDefinite_comapStarRing N M) E.isUnitaryBimodEquivalence.2.2.1 u v w g k h'
  exact ⟨E.functor.map_injective (h2.1.trans (E.functor.map_zero _ _).symm),
    E.functor.map_injective (h2.2.trans (E.functor.map_zero _ _).symm)⟩

set_option maxSynthPendingDepth 3 in
/-- **A unitary monoidal equivalence onto the even part is a unitary monoidal equivalence with
the even bimodules with inner products.** The functor of a unitary monoidal equivalence of `U`
onto the even part of a subfactor `N ≤ M` is the composite of a functor `Ψ` from `U` to the
category of the even bimodules with a chosen inner product with values in `N`, whose dagger is
the adjoint, and of the functor that forgets the inner products, where `Ψ` is a unitary monoidal
equivalence in the sense of monoidal categories with daggers: a full tensor functor that is
unitary monoidal and reaches every object up to a unitary isomorphism. Here `Ψ u` is the
bimodule `L u` with the inner product `φ u`. -/
theorem exists_isUnitaryMonoidalEquivalence_of_unitaryMonoidalEquivalence
    (E : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) :
    letI := comapStarRing N M
    haveI := starModule_comapStarRing N M
    ∃ (Ψ : U ⥤ FormBimod (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)))
      (_ : Ψ.Monoidal), TensorCat.IsUnitaryMonoidalEquivalence Ψ ∧
        Ψ ⋙ FormBimod.forget _ = E.functor := by
  let _ := comapStarRing N M
  have := starModule_comapStarRing N M
  obtain ⟨G, hGm, φ, hG, hGE⟩ : ∃ (G : U ⥤ (IsEvenBimodule
      (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)).FullSubcategory) (_ : G.Monoidal)
      (φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat),
      IsUnitaryBimodEquivalence G φ ∧ G = E.functor :=
    ⟨E.functor, E.monoidal, E.form, E.isUnitaryBimodEquivalence, rfl⟩
  exact ⟨FormBimod.lift _ (G ⋙ ObjectProperty.ι _) (fun u => (G.obj u).property) φ,
    inferInstance,
    ((isUnitaryBimodEquivalence_iff_isUnitaryMonoidalEquivalence_lift G φ).1 hG).2, hGE⟩

/-- **Unitary monoidal equivalences onto the even part are invariant under monoidal natural
isomorphisms.** A monoidal functor to the even part of a subfactor that is isomorphic, by a
monoidal natural isomorphism, to the functor of a unitary monoidal equivalence is the functor of
a unitary monoidal equivalence: the inner products are carried along the isomorphism. -/
theorem exists_functor_eq_of_iso (E : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin)
    (G' : U ⥤ EvenPart N M hN hM hNM hfin) [G'.Monoidal] (e : E.functor ≅ G')
    [NatTrans.IsMonoidal e.hom] :
    ∃ E' : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin, E'.functor = G' :=
  ⟨{ functor := G'
     form := _
     isUnitaryBimodEquivalence := @IsUnitaryBimodEquivalence.of_iso _ _ _ (comapStarRing N M) U
       _ _ _ _ _ (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) _
       E.functor G' E.monoidal ‹G'.Monoidal› E.form E.isUnitaryBimodEquivalence e ‹_› }, rfl⟩

/-- **Unitary monoidal equivalences onto the even part are carried along unitary monoidal
equivalences of the sources.** If `L` with the inner products `φ` is a unitary monoidal
equivalence of `U` onto the even part of a subfactor and `F : V ⥤ U` is a unitary monoidal
equivalence of monoidal categories with daggers (a full tensor functor that is unitary monoidal
and reaches every object of `U` up to a unitary isomorphism), then `L ∘ F` is the functor of a
unitary monoidal equivalence of `V` onto the even part, with the inner products `φ (F v)`. So
the notion does not depend on the way in which the source is presented. -/
theorem exists_functor_eq_comp_of_isUnitaryMonoidalEquivalence
    {V : Type u₂} [Category.{v₂} V] [Preadditive V] [Linear ℂ V] [MonoidalCategory V]
    [TensorCat.DaggerCategory V]
    (E : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) (F : V ⥤ U) [F.Monoidal]
    (hF : TensorCat.IsUnitaryMonoidalEquivalence F) :
    ∃ E' : EvenPart.UnitaryMonoidalEquivalence V N M hN hM hNM hfin,
      E'.functor = F ⋙ E.functor :=
  ⟨{ functor := F ⋙ E.functor
     form := fun v => E.form (F.obj v)
     isUnitaryBimodEquivalence := @isUnitaryBimodEquivalence_comp _ _ _ (comapStarRing N M) U
       _ _ _ _ _ (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) _
       E.functor E.monoidal E.form V _ _ _ _ _ F ‹F.Monoidal› hF E.isUnitaryBimodEquivalence },
    rfl⟩

set_option maxSynthPendingDepth 3 in
/-- **On a unitary fusion category, a unitary tensor equivalence onto the even part is a unitary
monoidal equivalence onto the even part.** Let `U` be a unitary fusion category in the sense of
C*-categories and `G` a monoidal functor from `U` to the even part of a subfactor that is a
tensor functor and an equivalence of categories, with inner products `φ` on its values for which
it is unitary: `G` sends daggers to adjoints and its structure maps are isometric. Then `G` with
`φ` is a unitary monoidal equivalence of `U` onto the even part: the last condition, that every
even bimodule with every inner product is isometrically isomorphic to a value of `G`, holds by
itself, by the polar decomposition of an isomorphism. -/
theorem exists_functor_eq_of_isCStarFusion [TensorCat.IsFusion ℂ U] [TensorCat.IsCStarFusion U]
    (G : U ⥤ EvenPart N M hN hM hNM hfin) [G.Monoidal]
    (φ : ∀ u : U, @BimodPairing _ _ _ (comapStarRing N M) (G.obj u).obj.toModuleCat)
    (hT : TensorCat.IsTensorFunctor ℂ G) (hE : G.IsEquivalence)
    (hU : @IsUnitaryBimodFunctor _ _ _ (comapStarRing N M) U _ _ _ _ _
      (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) _ G ‹G.Monoidal› φ) :
    ∃ E : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin, E.functor = G :=
  ⟨{ functor := G
     form := φ
     isUnitaryBimodEquivalence := @isUnitaryBimodEquivalence_of_isCStarFusion _ _ _
       (comapStarRing N M) (starModule_comapStarRing N M) U _ _ _ _ _
       (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) _
       (isStarDefinite_comapStarRing N M) _ _ G ‹G.Monoidal› φ hT hE hU }, rfl⟩

set_option maxSynthPendingDepth 3 in
/-- **The dagger of the source is determined by a unitary monoidal equivalence.** Let `L` with
the inner products `φ` be a unitary monoidal equivalence onto the even part of a subfactor. If
`k : v ⟶ u` is a morphism of the source whose image is an adjoint of the image of `g : u ⟶ v`,
that is `⟨L k y, x⟩ = ⟨y, L g x⟩` for all `x` in `L u` and `y` in `L v`, then `k` is the dagger
of `g`. -/
theorem eq_dagger_of_unitaryMonoidalEquivalence
    (E : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) {u v : U} (g : u ⟶ v)
    (k : v ⟶ u)
    (hk : ∀ (y : (E.functor.obj v).obj) (x : (E.functor.obj u).obj),
      E.form u ((E.functor.map k).hom.hom y) x = E.form v y ((E.functor.map g).hom.hom x)) :
    k = dagger g := by
  have hfaith : E.functor.Faithful := E.isUnitaryBimodEquivalence.1.2.2.1
  exact E.functor.map_injective
    (@map_eq_map_dagger_of_isUnitaryBimodFunctor _ _ _ (comapStarRing N M) U _ _ _ _ _
      (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) _ E.functor
      E.monoidal E.form E.isUnitaryBimodEquivalence.2.2.1 u v g k hk)

set_option maxSynthPendingDepth 3 in
/-- **The bimodule `M` with the inner product of the subfactor is a value.** For a unitary
monoidal equivalence `L` onto the even part of a subfactor `N ≤ M` of finite index there are the
trace `τ` of `M`, the conditional expectation `E₀` of `M` onto `N` that preserves it, an object
`u` and an isomorphism `i` of the bimodule `L u` onto the bimodule `M` under which the inner
product of `L u` is the inner product of the subfactor: `⟨i⁻¹ x, i⁻¹ y⟩ = E₀ (x⋆ y)`. -/
theorem exists_iso_form_eq_expectation
    (E : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) :
    ∃ (τ : (H →L[ℂ] H) → ℂ) (E₀ : (H →L[ℂ] H) → (H →L[ℂ] H)) (u : U)
      (i : E.functor.obj u ≅ (EvenPart.algebra N M hN hM hNM hfin).X),
      IsConditionalExpectation N M τ E₀ ∧ ∀ x y : ↥M.toSubalgebra,
        (((E.form u
          (i.inv.hom.hom
            (inclusionBimodule.equiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) x))
          (i.inv.hom.hom
            (inclusionBimodule.equiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) y)) :
            ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) : ↥M.toSubalgebra) :
              H →L[ℂ] H) = E₀ (star (x : H →L[ℂ] H) * (y : H →L[ℂ] H)) := by
  have h := InnerProductBimoduleSanity.exists_bimodForm_subfactor N M hN hM hNM hfin
  obtain ⟨τ, E₀, φ, hE, hφ⟩ := h
  have h2 := E.isUnitaryBimodEquivalence.2.2.2 (EvenPart.algebra N M hN hM hNM hfin).X φ
  obtain ⟨u, i, hi⟩ := h2
  refine ⟨τ, E₀, u, i, hE, fun x y => ?_⟩
  have h4 : ∀ z : (EvenPart.algebra N M hN hM hNM hfin).X.obj,
      i.hom.hom.hom (i.inv.hom.hom z) = z := fun z =>
    congrArg (fun f : (EvenPart.algebra N M hN hM hNM hfin).X ⟶
      (EvenPart.algebra N M hN hM hNM hfin).X => f.hom.hom z) i.inv_hom_id
  have h3 := hi
    (i.inv.hom.hom
      (inclusionBimodule.equiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) x))
    (i.inv.hom.hom
      (inclusionBimodule.equiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) y))
  have h5 := (congrArg₂ (fun a b => φ a b)
    (h4 (inclusionBimodule.equiv (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) x))
    (h4 (inclusionBimodule.equiv
      (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) y))).symm.trans h3
  exact (congrArg (fun a : ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) =>
    ((a : ↥M.toSubalgebra) : H →L[ℂ] H)) h5).symm.trans (hφ x y)

/-- **Every subfactor of finite index has a monoidal category with a dagger, with a full and
faithful monoidal functor to its even part, that has no unitary monoidal equivalence onto the
even part.** For factors `N ≤ M` of type II₁ with `[M : N] < ∞`, the even bimodules with a chosen
inner product, the functor that forgets the inner products, and the adjoint re-signed by `-1` at
the bimodule `N` with the inner product `4 a⋆ b` and by `1` at the other objects: that dagger is
not positive, and a unitary monoidal equivalence sees the dagger as positive. -/
theorem exists_isEmpty_unitaryMonoidalEquivalence (N M : VonNeumannAlgebra H)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (U : Type (u + 1)) (_ : Category.{u} U) (_ : Preadditive U) (_ : Linear ℂ U)
      (_ : MonoidalCategory U) (_ : TensorCat.DaggerCategory U)
      (G : U ⥤ EvenPart N M hN hM hNM hfin) (_ : G.Monoidal),
      G.Full ∧ G.Faithful ∧
        IsEmpty (EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) := by
  let _ : StarRing ↥M.toSubalgebra :=
    starRingOfStarMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have : StarModule ℂ ↥M.toSubalgebra :=
    starModule_of_starMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  let _ := starRingOfStarMem (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    (star_mem_comap N M)
  have := starModule_of_starMem (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    (star_mem_comap N M)
  have hdef := isStarDefinite_comapStarRing N M
  have hnt : Nontrivial ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) :=
    @IsSimpleRing.instNontrivial _ _ (hN.isSimpleRing_comap hNM)
  obtain ⟨s, hs⟩ := @exists_resign_forall_not_isUnitaryBimodFunctor _ _ _ _ _
    (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) _ hdef hnt
  exact ⟨FormBimod (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)),
    inferInstance, inferInstance, inferInstance, inferInstance,
    TensorCat.DaggerCategory.resign inferInstance s, FormBimod.forget _,
    (inferInstance : (FormBimod.forget
      (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))).Monoidal),
    (inferInstance : (FormBimod.forget
      (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))).Full),
    (inferInstance : (FormBimod.forget
      (IsEvenBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))).Faithful),
    ⟨fun E => by
      cases E with
      | @mk F hFm φ hF => exact @hs F hFm hF.1.1 hF.1.2.2.1 φ hF.2.2.1⟩⟩

/-- **For a subfactor with a fusion even part, the dagger of the source is part of a unitary
monoidal equivalence onto the even part.** For factors `N ≤ M` of type II₁ with `[M : N] < ∞`
whose even part is a fusion category, there are a monoidal category `U` with a dagger and signs
`s` of its objects such that `U` has a unitary monoidal equivalence onto the even part and `U`
with its dagger re-signed by `s` (`TensorCat.Resigned U s`: the same category, where the adjoint
of `f : X ⟶ Y` is `(s X * s Y) • f†`) has none: `U` is the category of the even bimodules with a
chosen inner product, and `s` is `-1` at the bimodule `N` with the inner product `4 a⋆ b` and
`1` at all other objects. -/
theorem exists_nonempty_and_isEmpty_resign_unitaryMonoidalEquivalence (N M : VonNeumannAlgebra H)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤)
    [TensorCat.IsFusion ℂ (EvenPart N M hN hM hNM hfin)] :
    ∃ (U : Type (u + 1)) (_ : Category.{u} U) (_ : Preadditive U) (_ : Linear ℂ U)
      (_ : MonoidalCategory U) (_ : TensorCat.DaggerCategory U) (s : U → ℤˣ),
      Nonempty (EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) ∧
      IsEmpty (EvenPart.UnitaryMonoidalEquivalence (TensorCat.Resigned U s) N M hN hM hNM
        hfin) := by
  obtain ⟨τ, E₀, n, b₀, r, -, -, hE₀star, -, -, -, E, b, bs, tr, hE, hbc, hbsc, -, hEN, -, hEr,
    hb, -, -, -, -⟩ := exists_algebraic_data N M hN hM hNM hfin
  let _ : StarRing ↥M.toSubalgebra :=
    starRingOfStarMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have : StarModule ℂ ↥M.toSubalgebra :=
    starModule_of_starMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have : IsStarDefinite (H →L[ℂ] H) := isStarDefinite_continuousLinearMap
  have : IsStarDefinite ↥M.toSubalgebra :=
    isStarDefinite_of_starMem M.toSubalgebra (fun _ ha => star_mem (s := M) ha)
  have hF : TensorCat.IsFusion ℂ
      (EvenBimod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) :=
    ‹TensorCat.IsFusion ℂ (EvenPart N M hN hM hNM hfin)›
  have hEstar : ∀ x : ↥M.toSubalgebra, E (star x) = star (E x) := fun x =>
    Subtype.ext ((hE (star x)).trans ((hE₀star x x.2).trans (congrArg star (hE x).symm)))
  have hbs : ∀ j, bs j = star (b j) := fun j =>
    Subtype.ext ((hbsc j).trans (congrArg star (hbc j).symm))
  have hnt : Nontrivial ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) :=
    @IsSimpleRing.instNontrivial _ _ (hN.isSimpleRing_comap hNM)
  obtain ⟨U, i1, i2, i3, i4, d, s, ⟨G, hGm, φ, hG⟩, hnot⟩ :=
    exists_isUnitaryBimodEquivalence_and_forall_not_resigned (star_mem_comap N M) hEN hEr hEstar
      b (fun x => by simpa only [hbs] using hb x)
  refine ⟨U, i1, i2, i3, i4, d, s,
    ⟨{ functor := G, monoidal := hGm, form := φ, isUnitaryBimodEquivalence := hG }⟩,
    ⟨fun E' => ?_⟩⟩
  cases E' with
  | @mk G' hGm' φ' hG' => exact hnot G' hGm' φ' hG'

end Subfactor

/-! ### The C⋆-algebra of a subfactor -/

section CStar

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N M : VonNeumannAlgebra H)

/-- The norm of the C⋆-algebra `N` inside `M` is the operator norm. -/
theorem norm_comapCStarAlgebra (a : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) :
    @norm _ (comapCStarAlgebra N M).toNormedRing.toNorm a =
      ‖((a : M.toSubalgebra) : H →L[ℂ] H)‖ :=
  rfl

/-- The involution of the C⋆-algebra `N` inside `M` is the adjoint of operators. -/
theorem toStarRing_comapCStarAlgebra : (comapCStarAlgebra N M).toStarRing = comapStarRing N M :=
  rfl

/-- The ring of the C⋆-algebra `N` inside `M` is the ring of the subalgebra. -/
theorem toRing_comapCStarAlgebra :
    (comapCStarAlgebra N M).toNormedRing.toRing =
      (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra).toRing :=
  rfl

/-- The scalars act on the C⋆-algebra `N` inside `M` as on the subalgebra. -/
theorem toAlgebra_comapCStarAlgebra :
    (comapCStarAlgebra N M).toNormedAlgebra.toAlgebra =
      (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra).algebra :=
  rfl

variable {N M} {hN : N.IsIIOneFactor} {hM : M.IsIIOneFactor} {hNM : N ≤ M}
  {hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤}
  {U : Type u₁} [Category.{v₁} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
  [TensorCat.DaggerCategory U]

/-- **The inner products of a unitary monoidal equivalence onto the even part are positive and
definite.** For a unitary monoidal equivalence `L` onto the even part of a subfactor `N ≤ M` and
a vector `x` of a bimodule `L u`, the element `⟨x, x⟩` of `N` is a positive operator on the
Hilbert space, and it vanishes only for `x = 0`. -/
theorem isPositive_form_self_and_eq_zero_iff
    (E : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) (u : U)
    (x : (E.functor.obj u).obj) :
    ((((E.form u x x : ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) :
      ↥M.toSubalgebra) : H →L[ℂ] H)).IsPositive ∧ (E.form u x x = 0 ↔ x = 0) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [@BimodPairing.self_eq_sum _ _ _ (comapStarRing N M) _ (E.form u)
      (@BimodPairing.frame _ _ _ (comapStarRing N M) _ (E.form u)) x]
    show ((M.toSubalgebra.val.comp (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra).val)
      (∑ i, _)).IsPositive
    rw [map_sum]
    exact ContinuousLinearMap.isPositive_sum _ fun i _ =>
      ContinuousLinearMap.isPositive_adjoint_comp_self _
  · exact @BimodPairing.eq_zero_of_self_eq_zero _ _ _ (comapStarRing N M) _ (E.form u)
      (isStarDefinite_comapStarRing N M) x h
  · rw [h]
    exact @BimodPairing.map_zero_right _ _ _ (comapStarRing N M) _ (E.form u) 0

end CStar

/-! ### A hyperfinite subfactor -/

/-- **A unitary monoidal equivalence onto the even part of a hyperfinite subfactor.** There are
factors `N ≤ M` of type II₁ on a Hilbert space, with `M` hyperfinite and `[M : N] = 2`, a
unitary fusion category `U` and a unitary monoidal equivalence of `U` onto the even part of
`N ≤ M`: the subfactor of the von Neumann algebra of the finitary permutations of `ℕ` given by
the even permutations, which has finite depth. -/
theorem exists_isHyperfinite_unitaryMonoidalEquivalence :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
      (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤), M.IsHyperfiniteB ∧
        VonNeumannAlgebra.jonesIndex N M = 2 ∧
        ∃ (U : Type 1) (_ : Category.{0} U) (_ : Preadditive U) (_ : Linear ℂ U)
          (_ : MonoidalCategory U) (_ : TensorCat.IsFusion ℂ U) (_ : TensorCat.DaggerCategory U)
          (_ : TensorCat.IsUnitaryFusion U),
          Nonempty (EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) := by
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hfin, hhyp, h2, hfd, -⟩ :=
    EvenPartSanity.exists_isHyperfinite_evenPart
  have : TensorCat.IsFusion ℂ (EvenPart N M hN hM hNM hfin) :=
    (isFusion_evenBimod_iff_isFiniteDepth N M hN hM hNM hfin).2 hfd
  exact ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hfin, hhyp, h2,
    nonempty_unitaryMonoidalEquivalence_evenPart N M hN hM hNM hfin⟩

/-- **A unitary monoidal equivalence onto the even part of a hyperfinite subfactor that does not
survive a change of the dagger.** There are factors `N ≤ M` of type II₁ on a Hilbert space, with
`M` hyperfinite and `[M : N] = 2`, a monoidal category `U` with a dagger and signs `s` of its
objects such that `U` has a unitary monoidal equivalence onto the even part of `N ≤ M` and `U`
with its dagger re-signed by `s` (`TensorCat.Resigned U s`: the same category, where the adjoint
of `f : X ⟶ Y` is `(s X * s Y) • f†`) has none. -/
theorem exists_isHyperfinite_isEmpty_resign_unitaryMonoidalEquivalence :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
      (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤), M.IsHyperfiniteB ∧
        VonNeumannAlgebra.jonesIndex N M = 2 ∧
        ∃ (U : Type 1) (_ : Category.{0} U) (_ : Preadditive U) (_ : Linear ℂ U)
          (_ : MonoidalCategory U) (_ : TensorCat.DaggerCategory U) (s : U → ℤˣ),
          Nonempty (EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) ∧
          IsEmpty (EvenPart.UnitaryMonoidalEquivalence (TensorCat.Resigned U s) N M hN hM hNM
            hfin) := by
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hfin, hhyp, h2, hfd, -⟩ :=
    EvenPartSanity.exists_isHyperfinite_evenPart
  have : TensorCat.IsFusion ℂ (EvenPart N M hN hM hNM hfin) :=
    (isFusion_evenBimod_iff_isFiniteDepth N M hN hM hNM hfin).2 hfd
  exact ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hfin, hhyp, h2,
    exists_nonempty_and_isEmpty_resign_unitaryMonoidalEquivalence N M hN hM hNM hfin⟩

end Subfactor.UnitaryBimodFunctorSanity
