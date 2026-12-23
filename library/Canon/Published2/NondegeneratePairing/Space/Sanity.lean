/-
Tests for the space of pairings in a symmetric monoidal Segal space.
-/
import Canon.Lemmas.HigherCat.ComponentCategory
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.Links2.PairingSpace
import Canon.Published2.NondegeneratePairing.Space

/-!
# Tests for the space of pairings

* In a preordered commutative monoid, read as a symmetric monoidal category, the pairings are the
  pairs of elements with product at most `1`.
* An equivalence of symmetric monoidal Segal spaces gives an equivalence of the spaces of pairings.
-/

namespace Published2.NondegeneratePairing.SpaceTests

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open NUpleSimplicialSpace CobordismLow

variable {M : Type u} [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- In a preordered commutative monoid two elements `a` and `b` are the objects of a pairing
`a * b ⟶ 1` exactly when their product is at most `1`. -/
theorem exists_pairing_iff (a b : M) :
    (∃ v : (pairingSpace (orderedGamma M)) _⦋0⦌,
      orderedGamma.element ((object (orderedGamma M) 0).app (op ⦋0⦌) v) = a ∧
        orderedGamma.element ((object (orderedGamma M) 1).app (op ⦋0⦌) v) = b) ↔ a * b ≤ 1 := by
  constructor
  · rintro ⟨v, rfl, rfl⟩
    let w := (hoPullback.snd _ _).app (op ⦋0⦌) v
    let t : ((orderedGamma M).obj (2 : ℕ)).Obj := w.1
    let t₀ : ((orderedGamma M).obj (0 : ℕ)).Obj := w.2
    have h := le_of_hom_orderedGamma (hoCat.homMk
      (x := objMap ((orderedGamma M).map (SegalGamma.ofFun ![1, 1])) t)
      (y := objMap ((orderedGamma M).map (SegalGamma.unitHom (1 : ℕ))) t₀)
      (hoPullback.toFibre v rfl))
    rw [element_fold, element_unit] at h
    exact h
  · intro h
    obtain ⟨t, rfl, rfl⟩ := exists_pair a b
    obtain ⟨t₀⟩ : Nonempty ((orderedGamma M).obj (0 : ℕ)).Obj :=
      ⟨objMap ((orderedGamma M).map (SegalGamma.ofFun (m' := 0) ![0, 0])) t⟩
    obtain ⟨f⟩ := (nonempty_hom_orderedGamma_iff
      (objMap ((orderedGamma M).map (SegalGamma.ofFun ![1, 1])) t)
      (objMap ((orderedGamma M).map (SegalGamma.unitHom (1 : ℕ))) t₀)).2
        (by rwa [element_fold, element_unit])
    obtain ⟨e, -⟩ := hoCat.exists_homMk_eq (isSegalSpace_zeroSlice_of_isNFoldSegal
      ((isSymmetricMonoidal_orderedGamma M).1 (1 : ℕ))) f
    obtain ⟨v, h, hv, -⟩ := hoPullback.exists_toFibre_eq
      (g := ((orderedGamma M).map (SegalGamma.ofFun ![1, 1])).app (op (zeroIndex 1)) ≫
          ((orderedGamma M).obj (1 : ℕ)).map (toZero _).op ⊗ₘ
        ((orderedGamma M).map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 1)) ≫
          ((orderedGamma M).obj (1 : ℕ)).map (toZero _).op)
      (t, t₀) rfl e
    obtain rfl := congrArg Prod.fst hv
    exact ⟨v, rfl, rfl⟩

/-- A levelwise weak equivalence of symmetric monoidal Segal spaces whose levels are Kan complexes
gives a weak equivalence of the spaces of pairings, which respects the two objects of a pairing. -/
theorem exists_isWeakEquivalence {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (kA : ∀ m k, SSet.KanComplex ((A.obj m).obj k)) (kB : ∀ m k, SSet.KanComplex ((B.obj m).obj k))
    (φ : A ⟶ B) (hφ : ∀ m k, IsWeakEquivalence ((φ.app m).app k)) :
    ∃ e : pairingSpace A ⟶ pairingSpace B, IsWeakEquivalence e ∧
      ∀ i, e ≫ object B i = object A i ≫ (φ.app (1 : ℕ)).app (op (zeroIndex 1)) := by
  let f₁ := ((curryMap (φ.app (1 : ℕ))).app (op ⦋1⦌)).app (op (zeroIndex 0))
  let f₀ := ((curryMap (φ.app (1 : ℕ))).app (op ⦋0⦌)).app (op (zeroIndex 0))
  let g (m : ℕ) := (φ.app m).app (op (zeroIndex 1))
  have h₁ : (ArrowEnds.endpoints (A.obj (1 : ℕ))).app (op (zeroIndex 0)) ≫ (f₀ ⊗ₘ f₀) =
      f₁ ≫ (ArrowEnds.endpoints (B.obj (1 : ℕ))).app (op (zeroIndex 0)) := by
    have h (j : Fin 2) := congrArg (fun ψ => ψ.app (op (zeroIndex 0)))
      ((curryMap (φ.app (1 : ℕ))).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)
    exact (lift_map _ _ _ _).trans ((congrArg₂ lift (h 0) (h 1)).trans (comp_lift _ _ _).symm)
  have h₂ (m : ℕ) (a : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
      ((A.map a).app (op (zeroIndex 1)) ≫ (A.obj (1 : ℕ)).map (toZero _).op) ≫ f₀ =
        g m ≫ (B.map a).app (op (zeroIndex 1)) ≫ (B.obj (1 : ℕ)).map (toZero _).op := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((φ.app (1 : ℕ)).naturality (toZero _).op)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    exact congrArg (fun ψ => ψ.app (op (zeroIndex 1))) (φ.naturality a)
  have h₃ := (tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (· ⊗ₘ ·)
    (h₂ 2 (SegalGamma.ofFun ![1, 1])) (h₂ 0 (SegalGamma.unitHom (1 : ℕ)))).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)
  refine ⟨hoPullback.map f₁ (g 2 ⊗ₘ g 0) (f₀ ⊗ₘ f₀) h₁ h₃, ?_, fun i => ?_⟩
  · have kA' (a : SimplexCategory) :
        SSet.KanComplex (((A.obj (1 : ℕ)).curry.obj (op a)).obj (op (zeroIndex 0))) := kA _ _
    have kB' (a : SimplexCategory) :
        SSet.KanComplex (((B.obj (1 : ℕ)).curry.obj (op a)).obj (op (zeroIndex 0))) := kB _ _
    have (m : ℕ) := kA m (op (zeroIndex 1))
    have (m : ℕ) := kB m (op (zeroIndex 1))
    have t {X Y : SSet.{u}} (_ : X.KanComplex) (_ : Y.KanComplex) := kanComplex_tensor X Y
    have := t (kA (2 : ℕ) (op (zeroIndex 1))) (kA (0 : ℕ) (op (zeroIndex 1)))
    have := t (kB (2 : ℕ) (op (zeroIndex 1))) (kB (0 : ℕ) (op (zeroIndex 1)))
    have := t (kA' ⦋0⦌) (kA' ⦋0⦌)
    have := t (kB' ⦋0⦌) (kB' ⦋0⦌)
    have w₀ : IsWeakEquivalence f₀ := hφ _ _
    have w (m : ℕ) : IsWeakEquivalence (g m) := hφ _ _
    exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hφ _ _ : IsWeakEquivalence f₁)
      (isWeakEquivalence_tensorHom_of_kanComplex (w 2) (w 0))
      (isWeakEquivalence_tensorHom_of_kanComplex w₀ w₀) _ _
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_snd ..)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (hoPullback.snd _ _ ≫ ·) ((tensorHom_fst_assoc _ _ _).trans
      ((congrArg (fst _ _ ≫ ·) ?_).trans (Category.assoc _ _ _).symm))
    exact (congrArg (fun ψ => ψ.app (op (zeroIndex 1)))
      (φ.naturality (SegalGamma.segalMorphism 2 i))).symm

end Published2.NondegeneratePairing.SpaceTests
