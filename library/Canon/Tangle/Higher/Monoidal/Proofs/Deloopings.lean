import Canon.HigherCat.EnMonoidal
import Canon.Lemmas.HigherCat.LevelwiseAdjoints
import Canon.Lemmas.HigherCat.StrictModel
import Canon.Lemmas.Links2.Proofs.HigherCat.IteratedMonoid
import Canon.TangleGeneral.Free.Proofs.Freeness.Universe
import Canon.TangleGeneral.Local.Proofs.Coherent

/-!
# Pointed deloopings and `E_k`-monoidal higher categories

An `E_k`-monoidal `(∞, n)`-category is a `k`-fold iterated associative algebra in
`(∞, n)`-categories, and a `k`-monoidal complete `n`-fold Segal space is a `(k + n)`-fold Segal
space with only one morphism in each degree below `k`.  The two conditions on a `(k + n)`-uple
simplicial space are the same up to levelwise weak equivalence: an iterated algebra has contractible
spaces of these morphisms, and a delooping one point.  The monoidal functors are the maps of
iterated algebras, all coherent maps of these diagrams.  For `k ≥ 1` they are the pointed maps of
deloopings: a delooping has one object, so that a base point is no further choice.

So the tangle hypothesis, which is stated for pointed deloopings, holds for `E_k`-monoidal
categories and their monoidal functors.

## Main results

* `FurtherNotions.Deloopings.isIteratedMonoid_iff_isKMonoidal`: the objects agree.
* `FurtherNotions.Deloopings.isWeakEquivalence_forget_of_isKMonoidal`: the functors agree.
* `FurtherNotions.Deloopings.isWeakEquivalence_evalAt_point_of_enMonoidalCategory`: the tangle
  hypothesis for `E_k`-monoidal categories.
* `FurtherNotions.Deloopings.isWeakEquivalence_pointedEvalAt_of_enMonoidalCategory`: the same for
  pointed functors.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open CartesianMonoidalCategory (toUnit toUnit_unique)

noncomputable section

namespace FurtherNotions.Deloopings

variable {k n : ℕ} {Y : NUpleSimplicialSpace.{u} (k + n)}

/-- The levels of a `k`-monoidal Segal space with a `0` at one of the first `k` places are weakly
contractible. -/
theorem isWeakEquivalence_toUnit_of_isKMonoidal (h : IsKMonoidal k 0 Y) (i : Fin k)
    {x : Fin (k + n) → SimplexCategory} (hx : x (Fin.castAdd n i) = ⦋0⦌) :
    IsWeakEquivalence (toUnit (Y.obj (op x))) :=
  TangleGeneral.Free.isWeakEquivalence_toUnit_of_zero h.1.1 h.2 (Nat.le_add_right k n) x
    (i := Fin.castAdd n i) i.isLt hx

/-- A connected `k`-hybrid `(k + n)`-fold Segal space is a monoid in `(∞, n)`-categories in each of
its first `k` directions. -/
theorem isIteratedMonoid_of_isHybrid (h : IsHybrid (0 + k) Y)
    (hc : ∀ j : ℕ, j + 1 = k → IsJConnected j Y) : IsIteratedMonoid k Y :=
  ⟨fun a => isCompleteNFoldSegal_prependIndexFunctor_comp (fun _ x => h.1.1 _ x)
      (fun _ x => h.1.2 _ x) h.2.1 (fun j => h.2.2.1 _ (by simp)) a,
    fun i x hx => TangleGeneral.Free.isWeakEquivalence_toUnit_of_zero h.1 hc
      (Nat.le_add_right k n) x (i := Fin.castAdd n i) i.isLt hx, fun _ x => h.1.1 _ x⟩

/-- **The objects agree**: the `k`-fold iterated monoids in `(∞, n)`-categories, which carry the
`E_k`-monoidal `(∞, n)`-categories, are the diagrams of Kan complexes that have a levelwise weak
equivalence to a `k`-monoidal complete `n`-fold Segal space in delooped form. -/
theorem isIteratedMonoid_iff_isKMonoidal : IsIteratedMonoid k Y ↔
    (∀ K, SSet.KanComplex (Y.obj K)) ∧ ∃ (Z : NUpleSimplicialSpace.{u} (k + n)) (φ : Y ⟶ Z),
      (∀ K, IsWeakEquivalence (φ.app K)) ∧ IsKMonoidal k 0 Z := by
  refine ⟨fun h => ?_, fun ⟨kY, Z, φ, hφ, hZ⟩ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Published2.Links.HigherCat.isHybrid_and_isJConnected_of_isIteratedMonoid h
    exact ⟨fun K => h₁.2.1 K.unop, exists_isKMonoidal_of_isHybrid h₁ h₂⟩
  · exact isIteratedMonoid_of_isHybrid
      ((isHybrid_iff_of_levelwise φ kY (fun K => hZ.1.2.1 K.unop) hφ).2 hZ.1)
      fun j hj => (isJConnected_iff_of_levelwise φ hφ).2 (hZ.2 j hj)

/-- For `k ≥ 1` the coherent maps from a levelwise contractible diagram to a `k`-fold iterated
monoid form a contractible space. -/
theorem isWeakEquivalence_toUnit_coherentNat (hk : 1 ≤ k) (h : IsIteratedMonoid k Y)
    {A₀ : NUpleSimplicialSpace.{u} (k + n)}
    (hA₀ : ∀ K, IsWeakEquivalence (toUnit (A₀.obj K))) :
    IsWeakEquivalence (toUnit (coherentNat A₀ Y)) := by
  have hp : ∀ K, IsWeakEquivalence ((TangleGeneral.Local.toPoint A₀).app K) := fun K =>
    (TangleGeneral.Local.isWeakEquivalence_toUnit_representable_zero K).of_comp_right
      ((toUnit_unique ((TangleGeneral.Local.toPoint A₀).app K ≫ toUnit _) (toUnit _)).symm ▸ hA₀ K)
  exact (isWeakEquivalence_toUnit_iff
    (HigherCat.Bridge.isWeakEquivalence_precomp hp (isIteratedMonoid_iff_isKMonoidal.1 h).1)).1
    ((isWeakEquivalence_toUnit_iff
      (TangleGeneral.Local.isWeakEquivalence_evalAt_representable (zeroIndex (k + n)) Y)).2
      (h.2.1 ⟨0, hk⟩ _ rfl))

/-- **The functors agree**: for `k ≥ 1` the pointed maps from a diagram with a levelwise
contractible base to a `k`-fold iterated monoid are all coherent maps to it, the monoidal
functors. -/
theorem isWeakEquivalence_forget_of_isIteratedMonoid (hk : 1 ≤ k) (h : IsIteratedMonoid k Y)
    {A₀ A : NUpleSimplicialSpace.{u} (k + n)} (j : A₀ ⟶ A)
    (hA₀ : ∀ K, IsWeakEquivalence (toUnit (A₀.obj K))) (y : Y.Obj) :
    IsWeakEquivalence (pointedMapSpace.forget j Y y) :=
  TangleGeneral.Local.isWeakEquivalence_forget j (isIteratedMonoid_iff_isKMonoidal.1 h).1
    (isWeakEquivalence_toUnit_coherentNat hk h hA₀) y

/-- **The functors agree**: for `k ≥ 1` the pointed maps from a diagram with a levelwise
contractible base to the delooping of an `E_k`-monoidal category are all coherent maps to it, the
monoidal functors. -/
theorem isWeakEquivalence_forget_of_isKMonoidal (hk : 1 ≤ k) (h : IsKMonoidal k 0 Y)
    {A₀ A : NUpleSimplicialSpace.{u} (k + n)} (j : A₀ ⟶ A)
    (hA₀ : ∀ K, IsWeakEquivalence (toUnit (A₀.obj K))) (y : Y.Obj) :
    IsWeakEquivalence (pointedMapSpace.forget j Y y) :=
  isWeakEquivalence_forget_of_isIteratedMonoid hk (isIteratedMonoid_of_isHybrid h.1 h.2) j hA₀ y

/-- The empty tangles, lifted to any universe, are levelwise contractible. -/
theorem isWeakEquivalence_toUnit_intN_ulift (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      (toUnit ((HigherBord.IntN (k + n) ⋙ SSet.uliftFunctor.{u, 0}).obj K)) := by
  have hp : IsIso (toUnit (SSet.uliftFunctor.{u, 0}.obj (𝟙_ SSet.{0}))) := by
    have : ∀ m, IsIso ((toUnit (SSet.uliftFunctor.{u, 0}.obj (𝟙_ SSet.{0}))).app m) := fun m =>
      (isIso_iff_bijective _).2 ⟨fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ _ => rfl, fun _ => ⟨⟨PUnit.unit⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  exact (isWeakEquivalence_toUnit_iff
    (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map
      (HigherBord.IntN.isWeakEquivalence_toUnit (k + n) K))).2 (isWeakEquivalence_of_isIso _)

/-- **The tangle hypothesis for `E_k`-monoidal categories and their monoidal functors.**  Let
`k ≥ 1` and let `C` be an `E_k`-monoidal `(∞, n)`-category with duals and adjoints.  Evaluation at
the framed point is a weak equivalence from the space of monoidal functors from the framed tangles
to `C`, the coherent maps of iterated monoids, to the space of objects of `C`. -/
theorem isWeakEquivalence_evalAt_point_of_enMonoidalCategory (hk : 1 ≤ k)
    (C : EnMonoidalCategory.{u} k n)
    (hC : ∀ j, k ≤ j → j < k + n → AdmitsAdjoints j C.carrier) :
    IsWeakEquivalence (coherentNat.evalAt
      (F := HigherTangle.Tang 0 k n ⋙ SSet.uliftFunctor.{u, 0}) (G := C.carrier)
      (op (cellIndex (k + n) k)) (ULift.up (HigherTangle.Tang.point 0 k n))) := by
  obtain ⟨kC, Z, φ, hφ, h⟩ := isIteratedMonoid_iff_isKMonoidal.1 C.isIteratedMonoid
  have kZ : ∀ K, SSet.KanComplex (Z.obj K) := fun K => h.1.2.1 K.unop
  obtain ⟨z, -⟩ := (isWeakEquivalence_toUnit_of_isKMonoidal h (x := zeroIndex (k + n)) ⟨0, hk⟩
    rfl).bijective_mapπ₀.2 (SSet.π₀.mk PUnit.unit)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective z
  have hev := (isWeakEquivalence_forget_of_isKMonoidal hk h
    (Functor.whiskerRight (HigherTangle.Tang.empty 0 k n) SSet.uliftFunctor.{u, 0})
    isWeakEquivalence_toUnit_intN_ulift x).of_comp_left
      (TangleGeneral.isWeakEquivalence_evalAt_point_ulift_of_le n k Z h (fun j hj hj' =>
        (admitsAdjoints_iff_of_levelwise j φ kC kZ hφ).1 (hC j hj hj')) x)
  refine IsWeakEquivalence.of_comp_right (hφ (op (cellIndex (k + n) k))) ?_
  exact (congrArg IsWeakEquivalence (coherentNat.postcomp_evalAt φ _ _)).mp
    ((HigherCat.Bridge.isWeakEquivalence_postcomp _ hφ kC kZ).comp hev)

/-- **The tangle hypothesis for `E_k`-monoidal categories and pointed functors.**  Let `k ≥ 1` and
let `X` be an `E_k`-monoidal `(∞, n)`-category with duals and adjoints, and `x` a base point of the
iterated monoid.  Evaluation at the framed point is a weak equivalence from the space of pointed
maps of iterated monoids from the framed tangles to `X` to the space of objects of `X`. -/
theorem isWeakEquivalence_pointedEvalAt_of_enMonoidalCategory (n k : ℕ) (hk : 1 ≤ k)
    (X : EnMonoidalCategory.{u} k n) (hd : AdmitsAdjoints k X.carrier)
    (ha : ∀ j : ℕ, k < j → j < k + n → AdmitsAdjoints j X.carrier) (x : X.carrier.Obj) :
    IsWeakEquivalence (pointedMapSpace.evalAt
      (Functor.whiskerRight (HigherTangle.Tang.empty 0 k n) SSet.uliftFunctor.{u, 0}) X.carrier x
      (op fun i : Fin (k + n) => if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌)
      (ULift.up (HigherTangle.Tang.point 0 k n))) :=
  (isWeakEquivalence_forget_of_isIteratedMonoid hk X.isIteratedMonoid _
    isWeakEquivalence_toUnit_intN_ulift x).comp
    (isWeakEquivalence_evalAt_point_of_enMonoidalCategory hk X fun j hj hjN =>
      hj.eq_or_lt.elim (fun h => h ▸ hd) fun h => ha j h hjN)

end FurtherNotions.Deloopings
