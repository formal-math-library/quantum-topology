/-
The canonical commutative algebra in the square of the category of super vector spaces.
-/
import Canon.Lemmas.TensorCat.RelativeCenter
import Canon.Published.VecG.SingleTensorIso
import Canon.TensorCat.DeligneProduct
import Canon.TensorCat.SuperVec
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# The canonical algebra in the square of the category of super vector spaces

Let `f` be the odd line of the category `sVec` of super vector spaces over a field. The braiding of
`f` with itself is `-1`, so the braiding of `f ⊠ f` with itself in the Deligne product
`sVec ⊠ sVec` is the identity, and `𝟙 ⊠ 𝟙 ⊕ f ⊠ f` is a commutative algebra. It is the group
algebra of `ℤ/2`, with the basis vector of the element `a` in the summand `k_a ⊠ k_a`, where `k_a`
is the line of degree `a`.

## Main definition

* `Published.SuperVec.diagonalAlgebra k`: the commutative algebra `𝟙 ⊠ 𝟙 ⊕ f ⊠ f` in
  `sVec ⊠ sVec`.
-/

universe u v

namespace Published.SuperVec

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG groupCohomology

/-! ### The lines of a category of graded vector spaces -/

section Lines

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- Changing the degree of the target of `δ_g ⊗ δ_h ≅ δ_m` to an equal one. -/
theorem singleTensorIso_comp_eqToHom {g h m m' : G} (e : g * h = m) (e' : m = m') :
    (VecG.singleTensorIso (k := k) (ω := ω) e).hom ≫ eqToHom (congrArg (single k ω) e') =
      (VecG.singleTensorIso (e.trans e')).hom := by
  subst e'
  exact Category.comp_id _

/-- The isomorphism `δ_1 ⊗ δ_g ≅ δ_g` is the left unitor where the cocycle is trivial. -/
theorem singleTensorIso_one_left (g : G) (hω : ω.1 1 1 g = 1) :
    (VecG.singleTensorIso (k := k) (ω := ω) (one_mul g)).hom = (λ_ (single k ω g)).hom := by
  rw [leftUnitor_hom_eq]
  exact mono_congr (he := VecG.degPreserving_single (one_mul g)) (fun _ => rfl)
    fun _ => by simp [hω]

/-- The isomorphisms `δ_g ⊗ δ_h ≅ δ_m` are associative where the cocycle is trivial. -/
theorem singleTensorIso_assoc {a b c d e m : G} (h₁ : a * b = d) (h₂ : d * c = m) (h₃ : b * c = e)
    (h₄ : a * e = m) (hω : ω.1 a b c = 1) :
    ((VecG.singleTensorIso (k := k) (ω := ω) h₁).hom ⊗ₘ 𝟙 (single k ω c)) ≫
        (VecG.singleTensorIso h₂).hom =
      (α_ _ _ _).hom ≫ (𝟙 (single k ω a) ⊗ₘ (VecG.singleTensorIso h₃).hom) ≫
        (VecG.singleTensorIso h₄).hom := by
  simp only [VecG.singleTensorIso, monoIso_hom]
  rw [id_eq_mono, id_eq_mono, associator_hom_eq, tensorHom_mono, tensorHom_mono, mono_comp_mono,
    mono_comp_mono, mono_comp_mono]
  exact mono_congr (fun _ => rfl) fun _ => by simp [hω]

end Lines

/-- Exchanging the factors of `δ_a ⊗ δ_b` before the isomorphism with `δ_m` multiplies it by the
value of the braiding. -/
theorem braiding_comp_singleTensorIso {k : Type u} [CommRing k] {G : Type v} [CommGroup G]
    (ζ : mulAbelianCocycles₃ G kˣ) {a b m : G} (h : b * a = m) (h' : a * b = m) :
    (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) a)
        (single k (mulAbelianCocycles₃.toCocycle ζ) b)).hom ≫ (VecG.singleTensorIso h).hom =
      (ζ.1.2 a b : k) • (VecG.singleTensorIso h').hom := by
  simp only [VecG.singleTensorIso, monoIso_hom]
  rw [braiding_hom_eq, mono_comp_mono]
  refine hom_ext fun i j => ?_
  rw [mat_smul_apply, mat_mono_apply, mat_mono_apply]
  simp

/-! ### Multiplications on a graded family -/

section Family

attribute [local instance] Mat_.instMonoidalCategoryStruct_canon Mat_.instMonoidalCategory_canon
  Mat_.instBraidedCategory_canon

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {A : Type} [Fintype A]

/-- Let `X a` be a family of objects indexed by a monoid, with morphisms `X a ⊗ X b ⟶ X (a + b)`. If
these satisfy the unit law, so does the multiplication that they form on the direct sum of the
`X a`. -/
theorem graded_one_mul [AddMonoid A] {X : A → C} {e : 𝟙_ C ⟶ X 0}
    {m : ∀ a b, X a ⊗ X b ⟶ X (a + b)}
    (h : ∀ a, ((e ⊗ₘ 𝟙 (X a)) ≫ m 0 a) ≫ eqToHom (congrArg X (zero_add a)) = (λ_ (X a)).hom) :
    Mat_.mono (M := 𝟙_ (Mat_ C)) (N := ⟨A, X⟩) (fun _ => 0) (fun _ => e) ▷ ⟨A, X⟩ ≫
        Mat_.mono (M := (⟨A, X⟩ : Mat_ C) ⊗ ⟨A, X⟩) (fun p => p.1 + p.2) (fun p => m p.1 p.2) =
      (λ_ (⟨A, X⟩ : Mat_ C)).hom := by
  rw [Mat_.leftUnitor_hom_def, Mat_.whiskerRight_def, Mat_.id_eq_mono, Mat_.tensorHom_mono]
  exact (Mat_.mono_comp_mono _ _ _ _).trans (Mat_.mono_congr fun p => ⟨zero_add p.2, h p.2⟩)

/-- If the morphisms `X a ⊗ X b ⟶ X (a + b)` are associative, so is the multiplication that they
form on the direct sum of the `X a`. -/
theorem graded_mul_assoc [AddMonoid A] {X : A → C} {m : ∀ a b, X a ⊗ X b ⟶ X (a + b)}
    (h : ∀ a b c,
      ((m a b ⊗ₘ 𝟙 (X c)) ≫ m (a + b) c) ≫ eqToHom (congrArg X (add_assoc a b c)) =
        (α_ (X a) (X b) (X c)).hom ≫ (𝟙 (X a) ⊗ₘ m b c) ≫ m a (b + c)) :
    Mat_.mono (M := (⟨A, X⟩ : Mat_ C) ⊗ ⟨A, X⟩) (fun p => p.1 + p.2) (fun p => m p.1 p.2) ▷
          ⟨A, X⟩ ≫
        Mat_.mono (M := (⟨A, X⟩ : Mat_ C) ⊗ ⟨A, X⟩) (N := ⟨A, X⟩) (fun p => p.1 + p.2)
          (fun p => m p.1 p.2) =
      (α_ (⟨A, X⟩ : Mat_ C) ⟨A, X⟩ ⟨A, X⟩).hom ≫
        (⟨A, X⟩ ◁ Mat_.mono (M := (⟨A, X⟩ : Mat_ C) ⊗ ⟨A, X⟩) (fun p => p.1 + p.2)
          (fun p => m p.1 p.2)) ≫
        Mat_.mono (fun p => p.1 + p.2) (fun p => m p.1 p.2) := by
  rw [Mat_.associator_hom_def, Mat_.whiskerRight_def, Mat_.whiskerLeft_def, Mat_.id_eq_mono,
    Mat_.tensorHom_mono, Mat_.tensorHom_mono]
  refine (Mat_.mono_comp_mono _ _ _ _).trans (Eq.trans ?_
    ((congrArg _ (Mat_.mono_comp_mono _ _ _ _)).trans (Mat_.mono_comp_mono _ _ _ _)).symm)
  exact Mat_.mono_congr fun p => ⟨add_assoc p.1.1 p.1.2 p.2, h p.1.1 p.1.2 p.2⟩

/-- If the morphisms `X a ⊗ X b ⟶ X (a + b)` are commutative, so is the multiplication that they
form on the direct sum of the `X a`. -/
theorem graded_mul_comm [BraidedCategory C] [AddCommMonoid A] {X : A → C}
    {m : ∀ a b, X a ⊗ X b ⟶ X (a + b)}
    (h : ∀ a b, ((β_ (X a) (X b)).hom ≫ m b a) ≫ eqToHom (congrArg X (add_comm b a)) = m a b) :
    (β_ (⟨A, X⟩ : Mat_ C) ⟨A, X⟩).hom ≫
        Mat_.mono (M := (⟨A, X⟩ : Mat_ C) ⊗ ⟨A, X⟩) (fun p => p.1 + p.2) (fun p => m p.1 p.2) =
      Mat_.mono (M := (⟨A, X⟩ : Mat_ C) ⊗ ⟨A, X⟩) (N := ⟨A, X⟩) (fun p => p.1 + p.2)
        fun p => m p.1 p.2 := by
  rw [Mat_.braiding_def, Mat_.braiding_hom_def]
  exact (Mat_.mono_comp_mono _ _ _ _).trans
    (Mat_.mono_congr fun p => ⟨add_comm p.2 p.1, h p.1 p.2⟩)

/-- If the morphisms `X a ⊗ X b ⟶ X (a + b)` satisfy the left unit law and are commutative, the
multiplication that they form on the direct sum of the `X a` satisfies the right unit law. -/
theorem graded_mul_one [BraidedCategory C] [AddCommMonoid A] {X : A → C} {e : 𝟙_ C ⟶ X 0}
    {m : ∀ a b, X a ⊗ X b ⟶ X (a + b)}
    (h : ∀ a, ((e ⊗ₘ 𝟙 (X a)) ≫ m 0 a) ≫ eqToHom (congrArg X (zero_add a)) = (λ_ (X a)).hom)
    (h' : ∀ a b, ((β_ (X a) (X b)).hom ≫ m b a) ≫ eqToHom (congrArg X (add_comm b a)) = m a b) :
    ⟨A, X⟩ ◁ Mat_.mono (M := 𝟙_ (Mat_ C)) (N := ⟨A, X⟩) (fun _ => 0) (fun _ => e) ≫
        Mat_.mono (M := (⟨A, X⟩ : Mat_ C) ⊗ ⟨A, X⟩) (fun p => p.1 + p.2) (fun p => m p.1 p.2) =
      (ρ_ (⟨A, X⟩ : Mat_ C)).hom := by
  rw [← graded_mul_comm h', BraidedCategory.braiding_naturality_right_assoc, graded_one_mul h,
    braiding_leftUnitor]

end Family

/-! ### The algebra in the square of the category of super vector spaces -/

variable (k : Type u) [Field k]

/-- The line `k_a`, the field `k` in the degree `a` of `ℤ/2`, as a super vector space: the unit
object for `a = 0` and the odd line `f` for `a = 1`. -/
abbrev line (a : ZMod 2) : (SuperVec k).1 :=
  single k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)) (Multiplicative.ofAdd a)

/-- The object `k_a ⊠ k_a` of the product of the category of super vector spaces with itself. -/
abbrev diagonalLine (a : ZMod 2) : LinearProduct k (SuperVec k).1 (SuperVec k).1 :=
  (line k a, line k a)

/-- The canonical isomorphism `k_a ⊗ k_b ≅ k_(a + b)` of super vector spaces, which sends the
tensor product of the two basis vectors to the basis vector. For `a = b = 1` it is an isomorphism
`f ⊗ f ≅ 𝟙`. -/
def lineMul (a b : ZMod 2) : line k a ⊗ line k b ⟶ line k (a + b) :=
  Iso.hom (C := (SuperVec k).1) (VecG.singleTensorIso
    (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle k)) (ofAdd_add a b).symm)

/-- The unit law of the isomorphisms `k_a ⊗ k_b ≅ k_(a + b)`. -/
theorem lineMul_zero_left (a : ZMod 2) :
    ((𝟙 (𝟙_ (SuperVec k).1) ⊗ₘ 𝟙 (line k a)) ≫ lineMul k 0 a) ≫
      eqToHom (congrArg (line k) (zero_add a)) = (λ_ (line k a)).hom := by
  refine (congrArg (· ≫ _) ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
    (Category.id_comp _))).trans ?_
  exact (singleTensorIso_comp_eqToHom (ofAdd_add 0 a).symm
    (congrArg Multiplicative.ofAdd (zero_add a))).trans (singleTensorIso_one_left _ rfl)

/-- The associativity of the isomorphisms `k_a ⊗ k_b ≅ k_(a + b)`. -/
theorem lineMul_assoc (a b c : ZMod 2) :
    ((lineMul k a b ⊗ₘ 𝟙 (line k c)) ≫ lineMul k (a + b) c) ≫
        eqToHom (congrArg (line k) (add_assoc a b c)) =
      (α_ (line k a) (line k b) (line k c)).hom ≫ (𝟙 (line k a) ⊗ₘ lineMul k b c) ≫
        lineMul k a (b + c) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (singleTensorIso_comp_eqToHom
    (ofAdd_add (a + b) c).symm (congrArg Multiplicative.ofAdd (add_assoc a b c)))).trans ?_)
  exact singleTensorIso_assoc _ _ _ _ rfl

/-- The isomorphisms `k_a ⊗ k_b ≅ k_(a + b)` commute up to the sign `(-1)^(a b)`. -/
theorem braiding_comp_lineMul (a b : ZMod 2) :
    ((β_ (line k a) (line k b)).hom ≫ lineMul k b a) ≫
        eqToHom (congrArg (line k) (add_comm b a)) =
      (zsign k (a * b) : k) • lineMul k a b := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (singleTensorIso_comp_eqToHom
    (ofAdd_add b a).symm (congrArg Multiplicative.ofAdd (add_comm b a)))).trans ?_)
  exact braiding_comp_singleTensorIso (sVecCocycle k) _ _

/-- The isomorphism of the objects `k_a ⊠ k_a` of two equal degrees is taken factorwise. -/
theorem eqToHom_diagonalLine {a b : ZMod 2} (h : a = b) :
    eqToHom (congrArg (diagonalLine k) h) =
      LinearProduct.homMk (p := diagonalLine k a) (q := diagonalLine k b)
        (eqToHom (congrArg (line k) h)) (eqToHom (congrArg (line k) h)) := by
  subst h
  rfl

/-- Two equal signs on the factors of a tensor `s ⊗ t` cancel. -/
theorem homMk_smul_smul {p q : LinearProduct k (SuperVec k).1 (SuperVec k).1} {c : k}
    (hc : c * c = 1) (s : p.1 ⟶ q.1) (t : p.2 ⟶ q.2) :
    LinearProduct.homMk (p := p) (q := q) (c • s) (c • t) = LinearProduct.homMk s t := by
  rw [LinearProduct.homMk_smul_left, LinearProduct.homMk_smul_right, smul_smul, hc, one_smul]

/-- The isomorphism `(k_a ⊠ k_a) ⊗ (k_b ⊠ k_b) ≅ k_(a + b) ⊠ k_(a + b)` that is in both factors the
canonical isomorphism `k_a ⊗ k_b ≅ k_(a + b)`. -/
def diagonalLineMul (a b : ZMod 2) :
    diagonalLine k a ⊗ diagonalLine k b ⟶ diagonalLine k (a + b) :=
  LinearProduct.homMk (lineMul k a b) (lineMul k a b)

/-- The unit law of the isomorphisms `(k_a ⊠ k_a) ⊗ (k_b ⊠ k_b) ≅ k_(a + b) ⊠ k_(a + b)`. -/
theorem diagonalLineMul_zero_left (a : ZMod 2) :
    (tensorHom (X₁ := 𝟙_ _) (Y₁ := diagonalLine k 0) (𝟙 (diagonalLine k 0)) (𝟙 (diagonalLine k a)) ≫
        diagonalLineMul k 0 a) ≫
      eqToHom (congrArg (diagonalLine k) (zero_add a)) = (λ_ (diagonalLine k a)).hom := by
  rw [eqToHom_diagonalLine k (zero_add a)]
  exact congrArg₂ (LinearProduct.homMk (p := 𝟙_ _ ⊗ diagonalLine k a) (q := diagonalLine k a))
    (lineMul_zero_left k a) (lineMul_zero_left k a)

/-- The associativity of the isomorphisms `(k_a ⊠ k_a) ⊗ (k_b ⊠ k_b) ≅ k_(a + b) ⊠ k_(a + b)`. -/
theorem diagonalLineMul_assoc (a b c : ZMod 2) :
    ((diagonalLineMul k a b ⊗ₘ 𝟙 (diagonalLine k c)) ≫ diagonalLineMul k (a + b) c) ≫
        eqToHom (congrArg (diagonalLine k) (add_assoc a b c)) =
      (α_ (diagonalLine k a) (diagonalLine k b) (diagonalLine k c)).hom ≫
        (𝟙 (diagonalLine k a) ⊗ₘ diagonalLineMul k b c) ≫ diagonalLineMul k a (b + c) := by
  rw [eqToHom_diagonalLine k (add_assoc a b c)]
  exact congrArg₂ (LinearProduct.homMk
    (p := (diagonalLine k a ⊗ diagonalLine k b) ⊗ diagonalLine k c)
    (q := diagonalLine k (a + (b + c)))) (lineMul_assoc k a b c) (lineMul_assoc k a b c)

/-- The isomorphisms `(k_a ⊠ k_a) ⊗ (k_b ⊠ k_b) ≅ k_(a + b) ⊠ k_(a + b)` are commutative, since the
signs of the two factors are equal. -/
theorem braiding_comp_diagonalLineMul (a b : ZMod 2) :
    ((β_ (diagonalLine k a) (diagonalLine k b)).hom ≫ diagonalLineMul k b a) ≫
      eqToHom (congrArg (diagonalLine k) (add_comm b a)) = diagonalLineMul k a b := by
  have hc : (zsign k (a * b) : k) * zsign k (a * b) = 1 := by
    rw [← Units.val_mul, ← zsign_add, CharTwo.add_self_eq_zero, zsign_zero, Units.val_one]
  rw [eqToHom_diagonalLine k (add_comm b a)]
  exact (congrArg₂ (LinearProduct.homMk (p := diagonalLine k a ⊗ diagonalLine k b)
    (q := diagonalLine k (a + b))) (braiding_comp_lineMul k a b)
      (braiding_comp_lineMul k a b)).trans (homMk_smul_smul k hc _ _)

/-- The canonical algebra `E = 𝟙 ⊠ 𝟙 ⊕ f ⊠ f` in the product `sVec ⊠ sVec` of the category of super
vector spaces over a field `k` with itself, where `f` is the odd line. It is a commutative algebra:

* the unit of `E` is the inclusion of the summand `𝟙 ⊠ 𝟙`;
* the product of the summand `f ⊠ f` with itself is the isomorphism `(f ⊠ f) ⊗ (f ⊠ f) ≅ 𝟙 ⊠ 𝟙`
  that is in both factors the isomorphism `f ⊗ f ≅ 𝟙`, `e ⊗ e ↦ 1`, for the basis vector `e` of `f`.
  It is commutative because the two signs `-1` of the braiding of `f` with itself cancel.

More uniformly, `E` is the direct sum of the objects `k_a ⊠ k_a` for `a` in `ℤ/2`, where `k_a` is
the line of degree `a`, and the product maps the summands of `a` and `b` to the summand of `a + b`.

Convention: the isomorphism `(f ⊠ f) ⊗ (f ⊠ f) ≅ 𝟙 ⊠ 𝟙` is unique up to a scalar, and over an algebraically closed field all choices give isomorphic algebras.

See more: jones-morrison-nikshych-rowell-g-crossed p.9
See more: lan-kong-wen-modular-extensions p.12 -/
noncomputable def diagonalAlgebra : CommMon (DeligneProduct k (SuperVec k).1 (SuperVec k).1) :=
  let E : DeligneProduct k (SuperVec k).1 (SuperVec k).1 := ⟨ZMod 2, diagonalLine k⟩
  letI : MonObj E :=
    { one := Mat_.mono (M := 𝟙_ _) (N := E) (fun _ => 0) fun _ => 𝟙 (diagonalLine k 0)
      mul := Mat_.mono (M := E ⊗ E) (N := E) (fun p => p.1 + p.2) fun p => diagonalLineMul k p.1 p.2
      one_mul := graded_one_mul (X := diagonalLine k) (m := diagonalLineMul k) <| by
        with_reducible_and_instances exact diagonalLineMul_zero_left k
      mul_one := graded_mul_one (X := diagonalLine k) (m := diagonalLineMul k)
        (by with_reducible_and_instances exact diagonalLineMul_zero_left k)
        (by with_reducible_and_instances exact braiding_comp_diagonalLineMul k)
      mul_assoc := graded_mul_assoc (X := diagonalLine k) (m := diagonalLineMul k) <| by
        with_reducible_and_instances exact diagonalLineMul_assoc k }
  haveI : IsCommMonObj E := ⟨graded_mul_comm (X := diagonalLine k) (m := diagonalLineMul k) <| by
    with_reducible_and_instances exact braiding_comp_diagonalLineMul k⟩
  ⟨E⟩

end Published.SuperVec
