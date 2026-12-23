/-
Tests for the Γ-set and the Γ-space of a commutative monoid.
-/
import Canon.HigherCat.Gamma.Sanity
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Published2.GammaMonoid
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the Γ-objects of a commutative monoid

For the Γ-set: its values on the Segal morphisms, on the fold map and on a numerical example, a
characterisation by these values, the natural maps between two Γ-sets, and a Γ-set that comes from
no monoid.  For the Γ-space: the strict Segal condition and the underlying simplicial set.  For the
Γ-object in n-uple simplicial spaces: it is a symmetric monoidal complete n-fold Segal space, and
for `n = 1` its values are the nerves of categories with only identity morphisms.
-/

namespace Published2.GammaMonoid.Sanity

universe u

open CategoryTheory HigherCat Simplicial Opposite Limits

/-- The composite of a morphism of `Γ` with prescribed values and another morphism. -/
theorem ofFun_comp {m k l : ℕ} (g : Fin m → Fin (k + 1)) (f : @Quiver.Hom SegalGamma _ k l)
    (h : Fin m → Fin (l + 1)) (hh : ∀ i, f.hom.toFun (g i) = h i) :
    SegalGamma.ofFun g ≫ f = SegalGamma.ofFun h :=
  SegalGamma.hom_ext fun j => by
    induction j using Fin.cases with
    | zero => exact f.hom.map_point
    | succ i => exact hh i

/-- The values of a Segal morphism. -/
theorem segalMorphism_eq_ofFun (m : ℕ) (β : Fin m) :
    SegalGamma.segalMorphism m β = SegalGamma.ofFun fun i => if i = β then 1 else 0 :=
  SegalGamma.hom_ext fun j => by
    induction j using Fin.cases with
    | zero => rfl
    | succ i => simp [SegalGamma.segalMorphism, SegalGamma.ofFun, Fin.ext_iff]

/-- Link. Each object of Segal's category is `⟨m⟩` for exactly one natural number `m`. -/
theorem bijective_ofNat : Function.Bijective SegalGamma.ofNat := Function.bijective_id

section GammaSet

variable {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- Value. The pointed map with `1 ↦ 1`, `2 ↦ 0`, `3 ↦ 1`, `4 ↦ 2` sends the quadruple
`(2, 3, 5, 7)` of natural numbers to `(2 + 5, 7)`. -/
theorem gammaSet_nat_value :
    (gammaSet.obj (AddCommMonCat.of ℕ)).map (SegalGamma.ofFun ![1, 0, 1, 2])
      ![2, 3, 5, 7] = ![7, 7] := by
  funext j
  fin_cases j <;> rfl

/-- Link. The Γ-set of a commutative monoid is the one in the tests of Segal's category. -/
theorem gammaSet_obj_eq_gammaOfMonoid (M : Type u) [AddCommMonoid M] :
    gammaSet.obj (AddCommMonCat.of M) = gammaOfMonoid M :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq <| congrArg (fun g => ↾g) <|
    funext fun a => funext fun j => Finset.sum_filter (fun i => f.hom.toFun i.succ = j.succ) a

/-- Link. A pointed map acts by the push-forward of tuples that the lemmas of the library use. -/
theorem gammaSet_map_eq_gammaPush {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (a : Fin m → M) :
    (gammaSet.obj (AddCommMonCat.of M)).map f a = gammaPush f.hom.toFun a := by
  funext j
  exact Finset.sum_filter (s := Finset.univ) (fun i : Fin m => f.hom.toFun i.succ = j.succ) a

/-- Property. The Segal morphism with the number `β` picks the entry `β` of a tuple. -/
theorem gammaSet_map_segalMorphism {m : ℕ} (β : Fin m) (a : Fin m → M) :
    (gammaSet.obj (AddCommMonCat.of M)).map (SegalGamma.segalMorphism m β) a = fun _ => a β := by
  rw [gammaSet_map_eq_gammaPush]
  exact gammaConst_map_segalMorphism (n := 0) m β a (op (zeroIndex 0)) (op ⦋0⦌)

/-- Property. The fold map of `⟨2⟩` adds the two entries of a pair. -/
theorem gammaSet_map_fold (a : Fin 2 → M) :
    (gammaSet.obj (AddCommMonCat.of M)).map SegalGamma.fold a = fun _ => a 0 + a 1 := by
  rw [gammaSet_map_eq_gammaPush]
  exact gammaConst_map_fold (n := 0) a (op (zeroIndex 0)) (op ⦋0⦌)

/-- Property. The map from `⟨0⟩` to `⟨1⟩` gives the zero element. -/
theorem gammaSet_map_fromZero (a : Fin 0 → M) :
    (gammaSet.obj (AddCommMonCat.of M)).map SegalGamma.fromZero a = fun _ => 0 := by
  rw [gammaSet_map_eq_gammaPush]
  exact gammaConst_map_fromZero (n := 0) a (op (zeroIndex 0)) (op ⦋0⦌)

/-- Characterisation. Let `F` be a Γ-set with bijections `e` from `F⟨m⟩` to the `m`-tuples, for all
`m`, through which the Segal morphisms are the projections and the fold map of `⟨2⟩` is the
addition of `M`.  Then `e` is an isomorphism from `F` to the Γ-set of `M`. -/
theorem gammaSet_unique (F : SegalGamma ⥤ Type u) (e : ∀ m : ℕ, F.obj m ≃ (Fin m → M))
    (hseg : ∀ (m : ℕ) (β : Fin m) (x : F.obj m),
      e 1 (F.map (SegalGamma.segalMorphism m β) x) = fun _ => e m x β)
    (hfold : ∀ x : F.obj (2 : ℕ), e 1 (F.map SegalGamma.fold x) = fun _ => e 2 x 0 + e 2 x 1)
    {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (x : F.obj m) :
    e k (F.map f x) = (gammaSet.obj (AddCommMonCat.of M)).map f (e m x) := by
  have hcomp : ∀ {a b c : ℕ} (p : @Quiver.Hom SegalGamma _ a b) (q : @Quiver.Hom SegalGamma _ b c)
      (y : F.obj a), F.map q (F.map p y) = F.map (p ≫ q) y := fun p q y => by
    rw [F.map_comp]; rfl
  have hsum : ∀ {a : ℕ} (g : Fin a → Fin 3) (h₁ h₂ h : Fin a → Fin 2)
      (_ : ∀ i, (if g i = 1 then 1 else 0) = h₁ i) (_ : ∀ i, (if g i = 2 then 1 else 0) = h₂ i)
      (_ : ∀ i, (if g i = 0 then 0 else 1) = h i) (y : F.obj a),
      e 1 (F.map (SegalGamma.ofFun h) y) 0 =
        e 1 (F.map (SegalGamma.ofFun h₁) y) 0 + e 1 (F.map (SegalGamma.ofFun h₂) y) 0 := by
    intro a g h₁ h₂ h hh₁ hh₂ hh y
    have e₁ : SegalGamma.ofFun g ≫ SegalGamma.segalMorphism 2 0 = SegalGamma.ofFun h₁ :=
      ofFun_comp g _ h₁ fun i => by
        rw [← hh₁ i]
        generalize g i = t
        revert t
        decide
    have e₂ : SegalGamma.ofFun g ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.ofFun h₂ :=
      ofFun_comp g _ h₂ fun i => by
        rw [← hh₂ i]
        generalize g i = t
        revert t
        decide
    have e₃ : SegalGamma.ofFun g ≫ SegalGamma.fold = SegalGamma.ofFun h :=
      ofFun_comp g _ h fun i => by
        rw [← hh i]
        rfl
    rw [← e₁, ← e₂, ← e₃, ← hcomp, ← hcomp, ← hcomp, hfold, hseg, hseg]
  have hid : ∀ y : F.obj (1 : ℕ), F.map (SegalGamma.ofFun ![1]) y = y := fun y => by
    have h1 : (SegalGamma.ofFun ![1] : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) = 𝟙 _ :=
      SegalGamma.hom_ext (m := 1) (m' := 1) fun j => by
        fin_cases j <;> rfl
    rw [h1, F.map_id]
    rfl
  have hzero : ∀ {a : ℕ} (y : F.obj a),
      e 1 (F.map (SegalGamma.ofFun fun _ => (0 : Fin 2)) y) 0 = 0 := by
    intro a y
    let w : F.obj (1 : ℕ) := (e 1).symm fun _ => 0
    have hw : e 1 w 0 = 0 := congrFun ((e 1).apply_symm_apply _) 0
    have h1 := hsum ![1] ![1] (fun _ => 0) ![1] (by decide) (by decide) (by decide) w
    rw [hid, hw, zero_add] at h1
    have h2 : ∀ {b : ℕ} (z : F.obj b), F.map (SegalGamma.ofFun fun _ => (0 : Fin 2)) z =
        F.map SegalGamma.fromZero (F.map (SegalGamma.ofFun fun _ => (0 : Fin 1)) z) := fun z => by
      rw [hcomp, ofFun_comp _ _ (fun _ => 0) fun _ => rfl]
    have h3 : F.map (SegalGamma.ofFun fun _ => (0 : Fin 1)) y =
        F.map (SegalGamma.ofFun fun _ => (0 : Fin 1)) w := (e 0).injective (Subsingleton.elim _ _)
    rw [h2, h3, ← h2, ← h1]
  have hfin : ∀ {a : ℕ} (S : Finset (Fin a)) (y : F.obj a),
      e 1 (F.map (SegalGamma.ofFun fun i => if i ∈ S then (1 : Fin 2) else 0) y) 0 =
        ∑ i ∈ S, e a y i := by
    intro a S y
    induction S using Finset.induction_on with
    | empty => simpa using hzero y
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, ← ih, hsum (fun l => if l = i then 1 else if l ∈ S then 2 else 0)
        (fun l => if l = i then 1 else 0) (fun l => if l ∈ S then 1 else 0)]
      · rw [← segalMorphism_eq_ofFun, hseg]
      · intro l
        by_cases h1 : l = i <;> by_cases h2 : l ∈ S <;> simp [h1, h2]
      · intro l
        rcases eq_or_ne l i with rfl | h1
        · simp [hi]
        · by_cases h2 : l ∈ S <;> simp [h1, h2]
      · intro l
        by_cases h1 : l = i <;> by_cases h2 : l ∈ S <;> simp [h1, h2]
  funext j
  have h1 : f ≫ SegalGamma.segalMorphism k j = SegalGamma.ofFun fun i =>
      if i ∈ ({i | f.hom.toFun i.succ = j.succ} : Finset (Fin m)) then (1 : Fin 2) else 0 :=
    SegalGamma.hom_ext (m := m) (m' := 1) fun i => by
      induction i using Fin.cases with
      | zero => exact (f ≫ SegalGamma.segalMorphism k j).hom.map_point
      | succ i =>
        simp [SegalGamma.segalMorphism, SegalGamma.ofFun, Fin.ext_iff, SegalGamma.comp_toFun]
  have h2 := congrFun (hseg k j (F.map f x)) 0
  rw [hcomp, h1, hfin] at h2
  exact h2.symm

/-- Characterisation. The natural maps from the Γ-set of a commutative monoid to that of another one
are those of the homomorphisms of monoids, each of a single homomorphism. -/
theorem bijective_gammaSet_map :
    Function.Bijective fun φ : AddCommMonCat.of M ⟶ AddCommMonCat.of N => gammaSet.map φ := by
  constructor
  · intro φ ψ h
    ext x
    exact congrFun (congrArg (fun η : gammaSet.obj (AddCommMonCat.of M) ⟶
      gammaSet.obj (AddCommMonCat.of N) => η.app (1 : ℕ) (fun _ => x)) h) 0
  · intro η
    have hη : ∀ {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (a : Fin m → M),
        η.app k ((gammaSet.obj (AddCommMonCat.of M)).map f a) =
          (gammaSet.obj (AddCommMonCat.of N)).map f (η.app m a) := fun f a =>
      NatTrans.naturality_apply η f a
    have h1 : ∀ {m : ℕ} (a : Fin m → M) (β : Fin m),
        η.app m a β = η.app (1 : ℕ) (fun _ => a β) 0 := fun a β =>
      (congrFun ((congrArg (η.app (1 : ℕ)) (gammaSet_map_segalMorphism β a)).symm.trans
        ((hη _ a).trans (gammaSet_map_segalMorphism β (η.app _ a)))) 0).symm
    refine ⟨AddCommMonCat.ofHom
      { toFun := fun x => η.app (1 : ℕ) (fun _ => x) 0
        map_zero' := ?_
        map_add' := fun x y => ?_ }, ?_⟩
    · exact congrFun ((congrArg (η.app (1 : ℕ)) (gammaSet_map_fromZero ![])).symm.trans
        ((hη _ _).trans (gammaSet_map_fromZero (η.app (0 : ℕ) ![])))) 0
    · exact (congrFun ((congrArg (η.app (1 : ℕ)) (gammaSet_map_fold ![x, y])).symm.trans
        ((hη _ _).trans (gammaSet_map_fold (η.app (2 : ℕ) ![x, y])))) 0).trans
        (congrArg₂ _ (h1 ![x, y] 0) (h1 ![x, y] 1))
    · ext m a
      funext β
      exact (h1 a β).symm

/-- Non-example. The Γ-set of the pointed maps `⟨1⟩ → ⟨m⟩`, which is the set `⟨m⟩` itself, is not
the Γ-set of a commutative monoid. -/
theorem coyoneda_not_iso_gammaSet (M : AddCommMonCat.{0}) :
    IsEmpty (coyoneda.obj (op (show SegalGamma from (1 : ℕ))) ≅ gammaSet.obj M) := by
  refine ⟨fun e => ?_⟩
  have hcard : ∀ m : ℕ, m + 1 = Nat.card M ^ m := fun m => by
    have h1 : Nat.card (@Quiver.Hom SegalGamma _ (1 : ℕ) m) = Nat.card (Fin m → M) :=
      Nat.card_congr (e.app m).toEquiv
    have h2 : (@Quiver.Hom SegalGamma _ (1 : ℕ) m) ≃ Fin (m + 1) :=
      { toFun := fun f => f.hom.toFun 1
        invFun := fun j => SegalGamma.ofFun fun _ => j
        left_inv := fun f => SegalGamma.hom_ext fun j => by
          fin_cases j
          · exact f.hom.map_point.symm
          · rfl
        right_inv := fun j => rfl }
    rw [Nat.card_congr h2, Nat.card_fin, Nat.card_fun, Nat.card_fin] at h1
    exact h1
  have h1 := hcard 1
  have h2 := hcard 2
  rw [pow_one] at h1
  rw [← h1] at h2
  exact absurd h2 (by decide)

end GammaSet

section GammaSpace

variable (A : SimplicialObject AddCommMonCat.{u})

/-- Property. The Γ-space of a simplicial commutative monoid satisfies the Segal condition
strictly: the value at `⟨m⟩` is the product of `m` copies of the value at `⟨1⟩`, the projections being
the maps of the Segal morphisms. -/
theorem nonempty_isLimit_gammaSpace (m : ℕ) :
    Nonempty (IsLimit (Fan.mk ((gammaSpace.obj A).obj m) fun β : Fin m =>
      (gammaSpace.obj A).map (SegalGamma.segalMorphism m β))) := by
  have hπ : ∀ (β : Fin m) (k : SimplexCategoryᵒᵖ) (a : Fin m → A.obj k),
      ((gammaSpace.obj A).map (SegalGamma.segalMorphism m β)).app k a = fun _ => a β :=
    fun β k a => gammaSet_map_segalMorphism β a
  refine ⟨Fan.IsLimit.mk _ (fun s =>
    { app := fun k => ↾fun x β => (s.proj β).app k x 0
      naturality := fun k l g => ?_ }) (fun s β => ?_) fun s f hf => ?_⟩
  · ext x
    funext β
    exact congrFun (NatTrans.naturality_apply (s.proj β) g x) 0
  · ext k x
    refine (hπ β k _).trans (funext fun j => ?_)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  · ext k x
    funext β
    have h1 := congrArg (fun η : s.pt ⟶ (gammaSpace.obj A).obj (1 : ℕ) => η.app k x 0) (hf β)
    exact (congrFun (hπ β k (f.app k x)) 0).symm.trans h1

/-- Value. The value at `⟨1⟩` is the underlying simplicial set, with its faces and degeneracies. -/
theorem nonempty_iso_gammaSpace_one :
    Nonempty ((gammaSpace.obj A).obj (1 : ℕ) ≅
      ((SimplicialObject.whiskering _ _).obj (forget AddCommMonCat)).obj A) := by
  refine ⟨NatIso.ofComponents (fun k => (Equiv.funUnique (Fin 1) (A.obj k)).toIso) fun g => ?_⟩
  ext x
  rfl

/-- Value. The fold map of `⟨2⟩` adds two simplices of the same degree. -/
theorem gammaSpace_map_fold (d : SimplexCategoryᵒᵖ) (x y : A.obj d) :
    ((gammaSpace.obj A).map SegalGamma.fold).app d ![x, y] = fun _ => x + y :=
  gammaSet_map_fold ![x, y]

end GammaSpace

section GammaObject

variable (n : ℕ) (M : Type u) [AddCommMonoid M]

/-- Link. It is the constant Γ-object of a commutative monoid that the lemmas of the library
use. -/
theorem gammaObject_obj_eq :
    (gammaObject n).obj (AddCommMonCat.of M) = (gammaConst n).obj (AddCommMonCat.of M) := by
  refine CategoryTheory.Functor.hext (fun m => rfl) fun m k f => heq_of_eq ?_
  ext l d a
  exact gammaSet_map_eq_gammaPush f a

/-- Property. A commutative monoid is a symmetric monoidal complete n-fold Segal space. -/
theorem isSymmetricMonoidalComplete_gammaObject :
    IsSymmetricMonoidalComplete ((gammaObject n).obj (AddCommMonCat.of M)) := by
  rw [gammaObject_obj_eq]
  exact isSymmetricMonoidalComplete_gammaConst n M

/-- Link. For `n = 1` the value at `⟨m⟩` is the nerve of the category whose objects are the
`m`-tuples of elements of `M` and whose morphisms are the identities, with discrete levels. -/
theorem nonempty_iso_nerve_gammaObject (m : ℕ) :
    Nonempty (((gammaObject 1).obj (AddCommMonCat.of M)).obj m ≅
      (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve (Discrete (Fin m → M)) ⋙
        SimplicialObject.const (Type u)) := by
  have hF : ∀ {k : ℕ} (F : ComposableArrows (Discrete (Fin m → M)) k) (i j : Fin (k + 1)),
      F.obj i = F.obj j := fun F i j => by
    rcases le_total i j with h | h
    · exact Discrete.ext (Discrete.eq_of_hom (F.map (homOfLE h)))
    · exact (Discrete.ext (Discrete.eq_of_hom (F.map (homOfLE h)))).symm
  refine ⟨NatIso.ofComponents (fun K => (SimplicialObject.const (Type u)).mapIso
    (Equiv.toIso
      { toFun := fun a => (Functor.const _).obj (Discrete.mk a)
        invFun := fun F => (ComposableArrows.left F).as
        left_inv := fun a => rfl
        right_inv := fun F => CategoryTheory.Functor.ext (fun i => hF F 0 i)
          fun i j f => Subsingleton.elim _ _ })) fun f => ?_⟩
  ext d a
  rfl

end GammaObject

end Published2.GammaMonoid.Sanity
