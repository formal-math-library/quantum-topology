/-
The matrices of Humphries' twists and of the handlebody in blocks of coloured pairs.
-/
import Canon.TensorCat.Modular
import Canon.TensorCat.TensorWord
import Mathlib.Algebra.DirectSum.Module

/-!
# Block systems of a surface of genus `g`

Colour each of `g` pairs of circles by one of finitely many objects.  A space glued from blocks
`Hom(𝟙, X₀ ⊗ X₀ᘁ ⊗ X₁ ⊗ X₁ᘁ ⊗ ⋯)` is determined by them, and an operator on it is known once
its matrix of morphisms between the words is.  This file has the matrices of the twists about a
seam, about a longitude and about a curve joining two pairs, and the vector and the form of the
handlebody in which the longitudes bound.

## Main definitions and results

* `ExtendedTheory.pairWord`, `ExtendedTheory.pairsMap`: the words and maps pair by pair.
* `ExtendedTheory.seamMatrix`, `ExtendedTheory.longitudeMatrix`, `ExtendedTheory.joinMatrix`:
  the matrices of the twists.
* `ExtendedTheory.handleVec`, `ExtendedTheory.handleForm`: the vector and the form.
* `ExtendedTheory.exists_linearEquiv_blocks`: two spaces glued from the same blocks are
  identified compatibly with every operator, vector and form of the same matrices up to scalars.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DirectSum

noncomputable section

namespace ReshetikhinTuraev.ExtendedTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {ι : Type*} (X : ι → C)

/-- The word of `g` coloured pairs: each object followed by its dual. -/
def pairWord : ∀ {g : ℕ}, (Fin g → ι) → List C
  | 0, _ => []
  | _ + 1, i => X (i 0) :: (X (i 0))ᘁ :: pairWord fun k => i k.succ

/-- The morphism of words which is given on each pair. -/
def pairsMap : ∀ {g : ℕ} {i j : Fin g → ι},
    (∀ k, X (i k) ⊗ (X (i k))ᘁ ⟶ X (j k) ⊗ (X (j k))ᘁ) →
      (tensorWord (pairWord X i) ⟶ tensorWord (pairWord X j))
  | 0, _, _, _ => 𝟙 _
  | _ + 1, _, _, f =>
    (α_ _ _ _).inv ≫ (f 0 ⊗ₘ pairsMap fun k => f k.succ) ≫ (α_ _ _ _).hom

/-- The curve about the second circle of the pair `k` and the first of the next: the two twists
and the square of the braiding. -/
def joinMap (θ : 𝟭 C ≅ 𝟭 C) : ∀ {g : ℕ} (i : Fin g → ι) (k : ℕ), k + 1 < g →
    (tensorWord (pairWord X i) ⟶ tensorWord (pairWord X i))
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | 1, _, k, h => absurd h (by omega)
  | g + 2, i, 0, _ =>
    let V : C := (X (i 0))ᘁ
    let W : C := X (i 1)
    let B : List C := (X (i 1))ᘁ :: pairWord X fun k : Fin g => i k.succ.succ
    X (i 0) ◁ (twistAt θ [] V (W :: B) ≫ twistAt θ [V] W B ≫ braidAt [] V W B ≫
      braidAt [] W V B)
  | _ + 2, i, k + 1, h =>
    X (i 0) ◁ (X (i 0))ᘁ ◁ joinMap θ (fun k => i k.succ) k (Nat.lt_of_succ_lt_succ h)

variable {𝕜 : Type*} [Field 𝕜] [Preadditive C] [Linear 𝕜 C]

/-- The twist about the seam of the pair `k`. -/
def seamMatrix (𝕜 : Type*) [Field 𝕜] [Linear 𝕜 C] (θ : 𝟭 C ≅ 𝟭 C) {g : ℕ} (k : Fin g)
    (i j : Fin g → ι) :
    tensorWord (pairWord X i) ⟶ tensorWord (pairWord X j) :=
  open scoped Classical in
  if h : i = j then twistScalar 𝕜 θ (X (i k)) • eqToHom (congrArg (tensorWord ∘ pairWord X) h)
  else 0

/-- The twist about the longitude of the pair `k`: the two inverse twists of the seam around the
S-move, without its normalisation. -/
def longitudeMatrix (𝕜 : Type*) [Field 𝕜] [Linear 𝕜 C] (θ : 𝟭 C ≅ 𝟭 C) {g : ℕ} (k : Fin g)
    (i j : Fin g → ι) :
    tensorWord (pairWord X i) ⟶ tensorWord (pairWord X j) :=
  open scoped Classical in
  if h : ∀ m, m ≠ k → i m = j m then
    (ribbonScalarDim 𝕜 θ (X (j k)) *
        (twistScalar 𝕜 θ (X (i k)) * twistScalar 𝕜 θ (X (j k)))⁻¹) •
      pairsMap X fun m => if hm : m = k then loopMap θ (X (i m)) (X (j m))
        else eqToHom (congrArg (fun p => X p ⊗ (X p)ᘁ) (h m hm))
  else 0

/-- The twist about the curve which joins the pair `k` to the next. -/
def joinMatrix (θ : 𝟭 C ≅ 𝟭 C) {g : ℕ} (k : ℕ) (hk : k + 1 < g) (i j : Fin g → ι) :
    tensorWord (pairWord X i) ⟶ tensorWord (pairWord X j) :=
  open scoped Classical in
  if h : i = j then joinMap X θ i k hk ≫ eqToHom (congrArg (tensorWord ∘ pairWord X) h) else 0

/-- The vector of the handlebody in which the longitudes bound, without normalisation: the
coevaluations weighted by the dimensions. -/
def handleVec (𝕜 : Type*) [Field 𝕜] [Linear 𝕜 C] (θ : 𝟭 C ≅ 𝟭 C) : ∀ {g : ℕ} (i : Fin g → ι),
    𝟙_ C ⟶ tensorWord (pairWord X i)
  | 0, _ => 𝟙 _
  | _ + 1, i => ribbonScalarDim 𝕜 θ (X (i 0)) •
    ((λ_ (𝟙_ C)).inv ≫ (η_ (X (i 0)) (X (i 0))ᘁ ⊗ₘ handleVec 𝕜 θ fun k => i k.succ) ≫
      (α_ _ _ _).hom)

/-- The form of the handlebody in which the longitudes bound: the evaluations of all pairs. -/
def handleForm (θ : 𝟭 C ≅ 𝟭 C) : ∀ {g : ℕ} (i : Fin g → ι), tensorWord (pairWord X i) ⟶ 𝟙_ C
  | 0, _ => 𝟙 _
  | _ + 1, i => (α_ _ _ _).inv ≫
    (rightEval θ (X (i 0)) ⊗ₘ handleForm θ fun k => i k.succ) ≫ (λ_ (𝟙_ C)).hom

/-- Two modules which are the direct sum of one family are identified over the family. -/
theorem exists_linearEquiv_toModule {R κ : Type*} [CommRing R] [DecidableEq κ] {M : κ → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {N N' : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] {f : ∀ i, M i →ₗ[R] N} {f' : ∀ i, M i →ₗ[R] N'}
    (h : Function.Bijective (DirectSum.toModule R κ N f))
    (h' : Function.Bijective (DirectSum.toModule R κ N' f')) :
    ∃ Φ : N ≃ₗ[R] N', ∀ i u, Φ (f i u) = f' i u := by
  refine ⟨(LinearEquiv.ofBijective _ h).symm.trans (LinearEquiv.ofBijective _ h'), fun i u => ?_⟩
  have he : (LinearEquiv.ofBijective _ h).symm (f i u) = DirectSum.lof R κ M i u :=
    (LinearEquiv.symm_apply_eq _).2 (DirectSum.toModule_lof R i u).symm
  rw [LinearEquiv.trans_apply, he]
  exact DirectSum.toModule_lof R i u

variable {X} {g : ℕ} [Fintype ι]

/-- An operator has a matrix up to a scalar. -/
def IsBlockOperator {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    (block : ∀ i : Fin g → ι, (𝟙_ C ⟶ tensorWord (pairWord X i)) →ₗ[𝕜] W) (f : W →ₗ[𝕜] W)
    (m : ∀ i j : Fin g → ι, tensorWord (pairWord X i) ⟶ tensorWord (pairWord X j)) : Prop :=
  ∃ c : 𝕜, c ≠ 0 ∧ ∀ i u, f (block i u) = c • ∑ j, block j (u ≫ m i j)

/-- A vector has given components in the blocks up to a scalar. -/
def IsBlockVector {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    (block : ∀ i : Fin g → ι, (𝟙_ C ⟶ tensorWord (pairWord X i)) →ₗ[𝕜] W) (v : W)
    (m : ∀ i : Fin g → ι, 𝟙_ C ⟶ tensorWord (pairWord X i)) : Prop :=
  ∃ c : 𝕜, c ≠ 0 ∧ v = c • ∑ j, block j (m j)

/-- A form is given by morphisms to the unit on the blocks up to a scalar. -/
def IsBlockForm {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    (block : ∀ i : Fin g → ι, (𝟙_ C ⟶ tensorWord (pairWord X i)) →ₗ[𝕜] W) (f : W →ₗ[𝕜] 𝕜)
    (m : ∀ i : Fin g → ι, tensorWord (pairWord X i) ⟶ 𝟙_ C) : Prop :=
  ∃ c : 𝕜, c ≠ 0 ∧ ∀ i u, f (block i u) = c * endScalar 𝕜 (u ≫ m i)

variable [DecidableEq ι] {W W' : Type*} [AddCommGroup W] [Module 𝕜 W] [AddCommGroup W']
  [Module 𝕜 W'] {block : ∀ i : Fin g → ι, (𝟙_ C ⟶ tensorWord (pairWord X i)) →ₗ[𝕜] W}
  {block' : ∀ i : Fin g → ι, (𝟙_ C ⟶ tensorWord (pairWord X i)) →ₗ[𝕜] W'}

omit [BraidedCategory C] [Fintype ι] in
/-- Linear maps from a space glued from blocks are determined on the blocks. -/
theorem ext_of_blocks (h : Function.Surjective (DirectSum.toModule 𝕜 _ W block)) {N : Type*}
    [AddCommGroup N] [Module 𝕜 N] {a b : W →ₗ[𝕜] N}
    (hab : ∀ i u, a (block i u) = b (block i u)) : a = b := LinearMap.ext fun w => by
  obtain ⟨x, rfl⟩ := h w
  exact LinearMap.congr_fun (DirectSum.linearMap_ext 𝕜 fun i => LinearMap.ext fun u => by
    simpa using hab i u : a ∘ₗ DirectSum.toModule 𝕜 _ W block =
      b ∘ₗ DirectSum.toModule 𝕜 _ W block) x

/-- Two spaces glued from the same blocks are identified, so that operators, vectors and forms
with the same matrices agree up to scalars. -/
theorem exists_linearEquiv_blocks (h : Function.Bijective (DirectSum.toModule 𝕜 _ W block))
    (h' : Function.Bijective (DirectSum.toModule 𝕜 _ W' block')) :
    ∃ Φ : W ≃ₗ[𝕜] W',
      (∀ f f' m, IsBlockOperator block f m → IsBlockOperator block' f' m →
        ∃ c : 𝕜, ∀ w, Φ (f w) = c • f' (Φ w)) ∧
      (∀ v v' m, IsBlockVector block v m → IsBlockVector block' v' m →
        ∃ c : 𝕜, Φ v = c • v') ∧
      ∀ f f' m, IsBlockForm block f m → IsBlockForm block' f' m →
        ∃ c : 𝕜, ∀ w, f w = c * f' (Φ w) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_toModule h h'
  refine ⟨Φ, ?_, ?_, ?_⟩
  · rintro f f' m ⟨c, -, hc⟩ ⟨c', hc', hf'⟩
    refine ⟨c / c', fun w => LinearMap.congr_fun
      (ext_of_blocks h.2 (a := Φ.toLinearMap ∘ₗ f) (b := (c / c') • f' ∘ₗ Φ.toLinearMap)
        fun i u => ?_) w⟩
    simp [hc, hf', hΦ, smul_smul, div_mul_cancel₀ c hc']
  · rintro v v' m ⟨c, -, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c / c', by simp [hΦ, smul_smul, div_mul_cancel₀ c hc']⟩
  · rintro f f' m ⟨c, -, hc⟩ ⟨c', hc', hf'⟩
    refine ⟨c / c', fun w => LinearMap.congr_fun
      (ext_of_blocks h.2 (a := f) (b := (c / c') • f' ∘ₗ Φ.toLinearMap) fun i u => ?_) w⟩
    simp [hc, hf', hΦ, ← mul_assoc, div_mul_cancel₀ c hc']

end ReshetikhinTuraev.ExtendedTheory
