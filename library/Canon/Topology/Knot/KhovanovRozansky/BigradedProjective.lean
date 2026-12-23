import Canon.CategoryTheory.Monoidal.TensorCategory.AddMonoidGradedVect
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Quotient

universe u

open CategoryTheory DirectSum

namespace KhovanovRozansky

variable {k : Type u} [Field k]

/-- A linear map `f : ⊕_p V^p → ⊕_p W^p` of the total spaces of two bigraded vector spaces is
graded of bidegree `d ∈ ℤ × ℤ`: it sends the summand `V^p` into the summand `W^{p + d}`, for
every `p`. The zero map is graded of every bidegree.
See more: Khovanov, Rozansky, Matrix factorizations and link homology I, p. 101, prose (pdf p. 101).
Catalogue: none; auxiliary to qt-con-category-of-bigraded-vector-spaces-modulo-scalars.
-/
def IsOfBidegree {V W : AddMonoidGradedVect k (ℤ × ℤ)}
    (f : (⨁ p, V p) →ₗ[k] ⨁ p, W p) (d : ℤ × ℤ) : Prop :=
  ∀ (p : ℤ × ℤ) (x : V p), ∃ y : W (p + d),
    f (lof k (ℤ × ℤ) (fun p => V p) p x) = lof k (ℤ × ℤ) (fun p => W p) (p + d) y

/-- The restriction `V^p → W^{p + d}` of a linear map `f` of total spaces: include `V^p`, apply
`f`, take the component in `W^{p + d}`. For `f` of bidegree `d` it is the restriction of `f`
(`IsOfBidegree.lof_eq`); for other `f` it forgets the other components.
See more: Khovanov, Rozansky, Matrix factorizations and link homology I, p. 101, prose (pdf p. 101).
Catalogue: none; auxiliary to qt-con-category-of-bigraded-vector-spaces-modulo-scalars.
-/
noncomputable def restrict {V W : AddMonoidGradedVect k (ℤ × ℤ)}
    (f : (⨁ p, V p) →ₗ[k] ⨁ p, W p) (d p : ℤ × ℤ) : V p →ₗ[k] W (p + d) :=
  component k (ℤ × ℤ) (fun p => W p) (p + d) ∘ₗ f ∘ₗ lof k (ℤ × ℤ) (fun p => V p) p

/-- A map of bidegree `d` restricts, on each summand `V^p`, to `restrict f d p : V^p → W^{p + d}`.
See more: Khovanov, Rozansky, Matrix factorizations and link homology I, p. 101, prose (pdf p. 101).
Catalogue: none; auxiliary to qt-con-category-of-bigraded-vector-spaces-modulo-scalars.
-/
theorem IsOfBidegree.lof_eq {V W : AddMonoidGradedVect k (ℤ × ℤ)}
    {f : (⨁ p, V p) →ₗ[k] ⨁ p, W p} {d : ℤ × ℤ} (hf : IsOfBidegree f d) (p : ℤ × ℤ)
    (x : V p) :
    f (lof k (ℤ × ℤ) (fun p => V p) p x) =
      lof k (ℤ × ℤ) (fun p => W p) (p + d) (restrict f d p x) := by
  obtain ⟨y, hy⟩ := hf p x
  simp only [restrict, LinearMap.coe_comp, Function.comp_apply, hy, component.lof_self]

/-- Maps of bidegrees `a` and `b` compose to a map of bidegree `a + b`.
See more: Khovanov, Rozansky, Matrix factorizations and link homology I, p. 101, prose (pdf p. 101).
Catalogue: none; auxiliary to qt-con-category-of-bigraded-vector-spaces-modulo-scalars.
-/
theorem IsOfBidegree.comp {U V W : AddMonoidGradedVect k (ℤ × ℤ)}
    {f : (⨁ p, U p) →ₗ[k] ⨁ p, V p} {g : (⨁ p, V p) →ₗ[k] ⨁ p, W p} {a b : ℤ × ℤ}
    (hf : IsOfBidegree f a) (hg : IsOfBidegree g b) : IsOfBidegree (g ∘ₗ f) (a + b) := by
  intro p x
  rw [← add_assoc]
  obtain ⟨y, hy⟩ := hf p x
  obtain ⟨z, hz⟩ := hg (p + a) y
  exact ⟨z, by rw [LinearMap.comp_apply, hy, hz]⟩

/-- A scalar multiple `λ f` of a map `f` of bidegree `d` is of bidegree `d`, so `f ∼ λ f` relates
graded maps to graded maps.
See more: Khovanov, Rozansky, Matrix factorizations and link homology I, p. 101, prose (pdf p. 101).
Catalogue: none; auxiliary to qt-con-category-of-bigraded-vector-spaces-modulo-scalars.
-/
theorem IsOfBidegree.smul {V W : AddMonoidGradedVect k (ℤ × ℤ)}
    {f : (⨁ p, V p) →ₗ[k] ⨁ p, W p} {d : ℤ × ℤ} (hf : IsOfBidegree f d) (c : k) :
    IsOfBidegree (c • f) d := by
  intro p x
  obtain ⟨y, hy⟩ := hf p x
  exact ⟨c • y, by rw [LinearMap.smul_apply, hy, map_smul]⟩

/-- Bigraded vector spaces over `k`, taken with the graded linear maps of every bidegree as
morphisms (`GradedHom`); a wrapper of `AddMonoidGradedVect k (ℤ × ℤ)`, whose own morphisms are
the maps of bidegree `0` only.
See more: Khovanov, Rozansky, Matrix factorizations and link homology I, p. 101, prose (pdf p. 101).
Catalogue: none; auxiliary to qt-con-category-of-bigraded-vector-spaces-modulo-scalars.
-/
structure BigradedAllDegrees (k : Type u) [Field k] : Type (u + 1) where
  /-- The underlying bigraded vector space `(V^p)_{p ∈ ℤ × ℤ}`. -/
  toGradedVect : AddMonoidGradedVect k (ℤ × ℤ)

/-- A graded linear map `V → W`: a linear map of total spaces `⊕_p V^p → ⊕_p W^p` that is graded
of some bidegree. The bidegree is not recorded (the zero map has every bidegree).
See more: Khovanov, Rozansky, Matrix factorizations and link homology I, p. 101, prose (pdf p. 101).
Catalogue: none; auxiliary to qt-con-category-of-bigraded-vector-spaces-modulo-scalars.
-/
@[ext] structure GradedHom (V W : BigradedAllDegrees k) where
  /-- The underlying linear map of total spaces. -/
  toLinearMap : (⨁ p, V.toGradedVect p) →ₗ[k] ⨁ p, W.toGradedVect p
  /-- It is graded of some bidegree `d`. -/
  exists_bidegree : ∃ d : ℤ × ℤ, IsOfBidegree toLinearMap d

/-- The category of bigraded vector spaces and graded linear maps of every bidegree: the identity
has bidegree `0`, and maps of bidegrees `a`, `b` compose to a map of bidegree `a + b`.
See more: Khovanov, Rozansky, Matrix factorizations and link homology I, p. 101, prose (pdf p. 101).
Catalogue: none; auxiliary to qt-con-category-of-bigraded-vector-spaces-modulo-scalars.
-/
instance BigradedAllDegrees.category : Category (BigradedAllDegrees k) where
  Hom := GradedHom
  id V := ⟨LinearMap.id, 0, fun p x => by rw [add_zero]; exact ⟨x, rfl⟩⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, f.exists_bidegree.elim fun a ha =>
    g.exists_bidegree.elim fun b hb => ⟨a + b, ha.comp hb⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The composite `f ≫ g` has underlying linear map `g ∘ f`.
See more: Khovanov, Rozansky, Matrix factorizations and link homology I, p. 101, prose (pdf p. 101).
Catalogue: none; auxiliary to qt-con-category-of-bigraded-vector-spaces-modulo-scalars.
-/
@[simp] theorem BigradedAllDegrees.comp_toLinearMap {U V W : BigradedAllDegrees k}
    (f : U ⟶ V) (g : V ⟶ W) :
    GradedHom.toLinearMap (f ≫ g) = g.toLinearMap ∘ₗ f.toLinearMap :=
  rfl

variable (k) in
/-- The equivalence relation `f ∼ λ f`, `λ ∈ k*`, on graded linear maps: `f` is related to `g`
iff `g = λ f` for some nonzero scalar `λ`. The scalar must be a unit: `λ = 0` is not allowed, so
a nonzero map is not related to `0`.
See more: Khovanov, Rozansky, Matrix factorizations and link homology I, p. 101, prose (pdf p. 101).
Catalogue: qt-con-category-of-bigraded-vector-spaces-modulo-scalars.
-/
def scalarRel : HomRel (BigradedAllDegrees k) :=
  fun _ _ f g => ∃ c : kˣ, g.toLinearMap = (c : k) • f.toLinearMap

/-- `f ∼ λ f` is an equivalence relation on each space of graded maps and is preserved by
composition on either side, so the quotient is a category whose morphisms are its classes.
See more: Khovanov, Rozansky, Matrix factorizations and link homology I, p. 101, prose (pdf p. 101).
Catalogue: qt-con-category-of-bigraded-vector-spaces-modulo-scalars.
-/
instance scalarRel.congruence : Congruence (scalarRel k) where
  equivalence :=
    { refl := fun f => ⟨1, by rw [Units.val_one, one_smul]⟩
      symm := fun ⟨c, h⟩ => ⟨c⁻¹, by rw [h, smul_smul, Units.inv_mul, one_smul]⟩
      trans := fun ⟨c, h⟩ ⟨c', h'⟩ => ⟨c' * c, by rw [h', h, smul_smul, Units.val_mul]⟩ }
  comp_left := by
    rintro _ _ _ f g g' ⟨c, h⟩
    exact ⟨c, by
      rw [BigradedAllDegrees.comp_toLinearMap, BigradedAllDegrees.comp_toLinearMap, h,
        LinearMap.smul_comp]⟩
  comp_right := by
    rintro _ _ _ f f' g ⟨c, h⟩
    exact ⟨c, by
      rw [BigradedAllDegrees.comp_toLinearMap, BigradedAllDegrees.comp_toLinearMap, h,
        LinearMap.comp_smul]⟩

variable (k) in
/-- The category of bigraded vector spaces over `k` with morphisms the graded linear maps under
the equivalence relation `f ∼ λ f`, `λ ∈ k*`: the quotient of `BigradedAllDegrees k` by
`scalarRel k`. For `k = ℚ` it is the print's category of bigraded `ℚ`-vector spaces.
See more: Khovanov, Rozansky, Matrix factorizations and link homology I, p. 101, prose (pdf p. 101).
Catalogue: qt-con-category-of-bigraded-vector-spaces-modulo-scalars.
-/
abbrev BigradedVectModScalars : Type (u + 1) :=
  CategoryTheory.Quotient (scalarRel k)

/-- Two graded linear maps have the same class in `BigradedVectModScalars k` iff one is a nonzero
multiple of the other.
See more: Khovanov, Rozansky, Matrix factorizations and link homology I, p. 101, prose (pdf p. 101).
Catalogue: qt-con-category-of-bigraded-vector-spaces-modulo-scalars.
-/
theorem BigradedVectModScalars.map_eq_map_iff {V W : BigradedAllDegrees k} (f g : V ⟶ W) :
    (Quotient.functor (scalarRel k)).map f = (Quotient.functor (scalarRel k)).map g ↔
      ∃ c : kˣ, g.toLinearMap = (c : k) • f.toLinearMap :=
  Quotient.functor_map_eq_iff _ f g

end KhovanovRozansky
