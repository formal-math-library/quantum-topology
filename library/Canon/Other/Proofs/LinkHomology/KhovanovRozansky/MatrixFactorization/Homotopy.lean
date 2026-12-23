import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.MatrixFactorization
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# The homotopy category of graded matrix factorizations

Homotopies have degree `-n - 1`; the category `hmf` consists of the factorizations with
finite-dimensional cohomology and the maps up to homotopy, with its shift functors.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

/-- A map of factorizations is null-homotopic if it is `d h + h d` for some odd map `h` of degree
`-n - 1`.


-/
def IsNullHomotopic {M N : MatrixFactorization n w} (f : M ⟶ N) : Prop :=
  ∃ h : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier, IsHomogeneousMap h (-(n + 1)) 1 ∧
    f.1 = N.differential ∘ₗ h + h ∘ₗ M.differential

lemma isNullHomotopic_zero (M N : MatrixFactorization n w) :
    IsNullHomotopic (0 : M ⟶ N) :=
  ⟨0, isHomogeneousMap_zero _ _, by
    rw [LinearMap.comp_zero, LinearMap.zero_comp, add_zero]
    exact (rfl : (0 : homSubgroup M N).1 = 0)⟩

lemma IsNullHomotopic.add {M N : MatrixFactorization n w} {f g : M ⟶ N} (hf : IsNullHomotopic f)
    (hg : IsNullHomotopic g) : IsNullHomotopic (f + g) := by
  obtain ⟨h, hh, hf⟩ := hf
  obtain ⟨k, hk, hg⟩ := hg
  exact ⟨h + k, hh.add hk, by
    refine (show (f + g).1 = f.1 + g.1 from rfl).trans ?_
    rw [hf, hg, LinearMap.comp_add, LinearMap.add_comp]; abel⟩

lemma IsNullHomotopic.neg {M N : MatrixFactorization n w} {f : M ⟶ N} (hf : IsNullHomotopic f) :
    IsNullHomotopic (-f) := by
  obtain ⟨h, hh, hf⟩ := hf
  exact ⟨-h, hh.neg, by
    refine (show (-f).1 = -f.1 from rfl).trans ?_
    rw [hf, LinearMap.comp_neg, LinearMap.neg_comp]; abel⟩

lemma IsNullHomotopic.comp_left {M N P : MatrixFactorization n w} (f : M ⟶ N) {g : N ⟶ P}
    (hg : IsNullHomotopic g) : IsNullHomotopic (f ≫ g) := by
  obtain ⟨h, hh, hg⟩ := hg
  refine ⟨h ∘ₗ f.1, by simpa using f.2.1.comp hh, ?_⟩
  show g.1 ∘ₗ f.1 = _
  rw [hg, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
    LinearMap.comp_assoc, f.2.2]

lemma IsNullHomotopic.comp_right {M N P : MatrixFactorization n w} {f : M ⟶ N} (g : N ⟶ P)
    (hf : IsNullHomotopic f) : IsNullHomotopic (f ≫ g) := by
  obtain ⟨h, hh, hf⟩ := hf
  refine ⟨g.1 ∘ₗ h, by simpa using hh.comp g.2.1, ?_⟩
  show g.1 ∘ₗ f.1 = _
  rw [hf, LinearMap.comp_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← g.2.2,
    LinearMap.comp_assoc]

variable (n w)

/-- Two maps of factorizations are homotopic if their difference is null-homotopic.


-/
def homotopic : HomRel (MatrixFactorization n w) := fun _ _ f g => IsNullHomotopic (f - g)

lemma homotopic_comp_left {M N P : MatrixFactorization n w} (f : M ⟶ N) {g g' : N ⟶ P}
    (h : homotopic n w g g') : homotopic n w (f ≫ g) (f ≫ g') := by
  show IsNullHomotopic (f ≫ g - f ≫ g')
  rw [← Preadditive.comp_sub]
  exact IsNullHomotopic.comp_left f h

lemma homotopic_comp_right {M N P : MatrixFactorization n w} {f f' : M ⟶ N} (g : N ⟶ P)
    (h : homotopic n w f f') : homotopic n w (f ≫ g) (f' ≫ g) := by
  show IsNullHomotopic (f ≫ g - f' ≫ g)
  rw [← Preadditive.sub_comp]
  exact IsNullHomotopic.comp_right g h

lemma homotopic_equivalence (M N : MatrixFactorization n w) :
    _root_.Equivalence (homotopic n w (X := M) (Y := N)) where
  refl f := by
    show IsNullHomotopic (f - f)
    rw [sub_self]
    exact isNullHomotopic_zero M N
  symm {f g} h := by
    show IsNullHomotopic (g - f)
    rw [← neg_sub]
    exact h.neg
  trans {f g h} h₁ h₂ := by
    show IsNullHomotopic (f - h)
    rw [← sub_add_sub_cancel f g h]
    exact h₁.add h₂

lemma homotopic_add {M N : MatrixFactorization n w} (f₁ f₂ g₁ g₂ : M ⟶ N)
    (h₁ : homotopic n w f₁ f₂) (h₂ : homotopic n w g₁ g₂) :
    homotopic n w (f₁ + g₁) (f₂ + g₂) := by
  show IsNullHomotopic _
  rw [add_sub_add_comm]
  exact h₁.add h₂

instance : Congruence (homotopic n w) where
  comp_left f _ _ h := homotopic_comp_left n w f h
  comp_right g h := homotopic_comp_right n w g h
  equivalence := homotopic_equivalence n w _ _

instance : Preadditive (CategoryTheory.Quotient (homotopic n w)) :=
  Quotient.preadditive _ fun _ _ f₁ f₂ g₁ g₂ h₁ h₂ => homotopic_add n w f₁ f₂ g₁ g₂ h₁ h₂

variable {n w}

lemma isNullHomotopic_shift {M N : MatrixFactorization n w} {f : M ⟶ N} (hf : IsNullHomotopic f)
    (p : ZMod 2) (q : ℤ) :
    IsNullHomotopic (⟨f.1, isHomogeneousMap_shift f.2.1 p q, shift_comp f.2.2 p q⟩ :
      M.shift p q ⟶ N.shift p q) := by
  obtain ⟨h, hh, he⟩ := hf
  by_cases hp : p = 0
  · refine ⟨h, isHomogeneousMap_shift hh p q, he.trans ?_⟩
    rw [shift_differential, shift_differential, if_pos hp, if_pos hp]
    rfl
  · refine ⟨-h, isHomogeneousMap_shift hh.neg p q, he.trans ?_⟩
    rw [shift_differential, shift_differential, if_neg hp, if_neg hp]
    refine LinearMap.ext fun v => ?_
    show N.differential (h v) + h (M.differential v) =
      -N.differential (-h v) + -h (-M.differential v)
    simp

variable (n w)

/-- The factorizations up to homotopy with finite-dimensional cohomology.


-/
def finiteCohomology : ObjectProperty (CategoryTheory.Quotient (homotopic n w)) :=
  fun X => X.as.HasFiniteCohomology

/-- The category `hmf_w`: graded factorizations with potential `w` and finite-dimensional
cohomology, with maps up to homotopy.


-/
abbrev HMF : Type 1 :=
  ObjectProperty.FullSubcategory (finiteCohomology n w)

variable {n w} in
/-- The factorization that an object of `hmf_w` is. -/
abbrev HMF.toFactorization (X : HMF n w) : MatrixFactorization n w := X.obj.as

/-- The shift `⟨p⟩{q}` on `hmf_w`.

-/
def shiftFunctor (p : ZMod 2) (q : ℤ) : HMF n w ⥤ HMF n w where
  obj X := ⟨⟨X.toFactorization.shift p q⟩, hasFiniteCohomology_shift X.property p q⟩
  map {X Y} f := ObjectProperty.homMk <|
    Quot.map (fun g : X.obj.as ⟶ Y.obj.as =>
      (⟨g.1, isHomogeneousMap_shift g.2.1 p q, shift_comp g.2.2 p q⟩ :
        X.obj.as.shift p q ⟶ Y.obj.as.shift p q))
      (fun g g' h => by
        rw [HomRel.compClosure_iff_self] at h ⊢
        exact isNullHomotopic_shift (f := g - g') h p q) f.hom
  map_id X := rfl
  map_comp {X Y Z} f g := by
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    induction f using Quot.ind
    induction g using Quot.ind
    rfl

instance (p : ZMod 2) (q : ℤ) : (shiftFunctor n w p q).Additive where
  map_add {X Y f g} := by
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    induction f using Quot.ind
    induction g using Quot.ind
    rfl

end MatrixFactorization

end Canon.LinkHomology.KhovanovRozansky
