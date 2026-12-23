import Mathlib.CategoryTheory.Linear.Basic
import Canon.RingTheory.NilHecke.Polynomial
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuiverHecke

noncomputable section

open MvPolynomial FreeAlgebra
open scoped Matrix

namespace QuantumGroup.DrinfeldJimbo

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] (A P C : Matrix ι ι ℤ)

/-- The root space `U_α = {u | K_μ u K_{-μ} = q^{(μ|α)} u ∀ μ}`, `α ∈ Q = ℤ^ι`.
See more: Berenstein–Zelevinsky, *Quantum cluster algebras*, §9.1, equation (9.4).
Catalogue: qt-def-weight-grading-of-a-quantized-enveloping-algebra. -/
def rootSpace (α : ι → ℤ) : Submodule (RatFunc k) (DrinfeldJimbo k A P C) :=
  ⨅ μ : ι → ℤ, LinearMap.eqLocus
    (LinearMap.mulLeft _ (K μ) ∘ₗ LinearMap.mulRight _ (K (-μ)))
    (((ratParam k ^ ((μ ᵥ* P) ⬝ᵥ α) : (RatFunc k)ˣ) : RatFunc k) • LinearMap.id)

end QuantumGroup.DrinfeldJimbo

/-- Dots `x` and same-label crossings `τ` on `n + 1` strands satisfy the nilHecke relations:
`τ_i² = 0`, braid, and the dot slides `τ_i x_i - x_{i+1} τ_i = 1 = x_i τ_i - τ_i x_{i+1}`; the
isotopy relations (dots commute, far crossings and dots commute) are included.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups III*,
Definition 3.1(v), eqs. (3.8)-(3.9).
Catalogue: qt-def-nilhecke-algebra-relations. -/
structure IsNilHeckeFamily {R : Type*} [Ring R] {n : ℕ} (x : Fin (n + 1) → R)
    (τ : Fin n → R) : Prop where
  dot_comm : ∀ a b, x a * x b = x b * x a
  sq : ∀ i, τ i * τ i = 0
  braid : ∀ i j : Fin n, j.1 = i.1 + 1 → τ i * τ j * τ i = τ j * τ i * τ j
  far : ∀ i j : Fin n, i.1 + 1 < j.1 → τ i * τ j = τ j * τ i
  dot_far : ∀ (i : Fin n) (a : Fin (n + 1)), a ≠ i.castSucc → a ≠ i.succ →
    τ i * x a = x a * τ i
  slide_left : ∀ i, τ i * x i.castSucc - x i.succ * τ i = 1
  slide_right : ∀ i, x i.castSucc * τ i - τ i * x i.succ = 1

namespace QuiverHecke

variable {I : Type*}

/-- `Seq(ν)`, `ν ∈ ℕ[I]`: the sequences in which each `i` occurs `ν_i` times.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups III*,
§6.4, unnumbered (proof of Lemma 6.16). Catalogue: qt-def-the-polynomial-algebra-po. -/
def Seq (ν : I →₀ ℕ) : Set (List I) := {l | (l : Multiset I) = Finsupp.toMultiset ν}

/-- `Poℓ_ν = ⊕_{i ∈ Seq(ν)} k[x_1, …, x_m]` (a finite sum).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups III*,
§6.4, unnumbered (proof of Lemma 6.16). Catalogue: qt-def-the-polynomial-algebra-po. -/
abbrev PolyRep (k : Type*) [CommRing k] (ν : I →₀ ℕ) : Type _ :=
  ∀ i : Seq ν, MvPolynomial (Fin i.1.length) k

/-- `φ(j) = Σ_{a<b} #(j_a ⟶ j_b)`, so `deg 1_j = φ(j) - φ(i₀)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*,
p. 22, prose.
Catalogue: qt-con-grading-on-the-representation-po. -/
def arrowCount [Quiver.{0} I] (l : List I) : ℕ :=
  ∑ a : Fin l.length, ∑ b : Fin l.length, if a < b then Nat.card (l.get a ⟶ l.get b) else 0

/-- Degree `d` of `Poℓ_ν` with `1_{i₀}` in degree `0`: `f 1_j` with `f` of degree `d - deg 1_j`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*,
p. 22, prose.
Catalogue: qt-con-grading-on-the-representation-po. -/
def polyRepGradedPart [Quiver.{0} I] (k : Type*) [CommRing k] {ν : I →₀ ℕ} (i₀ : Seq ν)
    (d : ℤ) : Submodule k (PolyRep k ν) := Submodule.pi Set.univ fun j : Seq ν =>
  weightedHomogeneousSubmodule k (fun _ : Fin j.1.length => (2 : ℤ))
    (d - ((arrowCount j.1 : ℤ) - arrowCount i₀.1))

end QuiverHecke

namespace AffineHecke

variable (F : Type*) [Field F] (n : ℕ) (I : Set Fˣ) (q : {q : Fˣ // q ≠ 1})

/-- `s_i` on the ambient product `∏_ν F[X^{±1}][…]` of `O' = QuiverHecke.qLocalizedRing F n q I`:
`(s_i f)_ν = s_i(f_{s_i ν})`.
See more: Rouquier, *2-Kac–Moody algebras*, §3.3, prose.
Catalogue: qt-def-the-non-unitary-algebra-o-hn. -/
def swapAct (i : Fin (n - 1)) :
    (∀ ν : Fin n → I, Localization (Submonoid.closure {f : MvPolynomial (Fin n) F |
      (∃ a, f = X a) ∨ ∃ a b, a ≠ b ∧
        ((ν a ≠ ν b ∧ f = X a - X b) ∨ (q.1 * ν a ≠ ν b ∧ f = C (q.1 : F) * X a - X b))})) →+*
      ∀ ν : Fin n → I, Localization (Submonoid.closure {f : MvPolynomial (Fin n) F |
        (∃ a, f = X a) ∨ ∃ a b, a ≠ b ∧
          ((ν a ≠ ν b ∧ f = X a - X b) ∨ (q.1 * ν a ≠ ν b ∧ f = C (q.1 : F) * X a - X b))}) :=
  RingHom.pi fun ν => (IsLocalization.map
    (M := Submonoid.closure {f | (∃ a, f = X a) ∨ ∃ a b, a ≠ b ∧
      (((ν ∘ QuiverHecke.sw i) a ≠ (ν ∘ QuiverHecke.sw i) b ∧ f = X a - X b) ∨
        (q.1 * (ν ∘ QuiverHecke.sw i) a ≠ (ν ∘ QuiverHecke.sw i) b ∧
          f = C (q.1 : F) * X a - X b))})
    (T := Submonoid.closure {f | (∃ a, f = X a) ∨ ∃ a b, a ≠ b ∧
      ((ν a ≠ ν b ∧ f = X a - X b) ∨ (q.1 * ν a ≠ ν b ∧ f = C (q.1 : F) * X a - X b))})
    _ (rename (QuiverHecke.sw i)).toRingHom
    (Submonoid.closure_le.2 fun f hf => Submonoid.mem_comap.2 <| Submonoid.subset_closure (by
      rcases hf with ⟨a, rfl⟩ | ⟨a, b, hab, ⟨hν, rfl⟩ | ⟨hν, rfl⟩⟩
      · exact .inl ⟨QuiverHecke.sw i a, by
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]⟩
      · exact .inr ⟨_, _, (QuiverHecke.sw i).injective.ne hab, .inl ⟨hν, by
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, rename_X]⟩⟩
      · exact .inr ⟨_, _, (QuiverHecke.sw i).injective.ne hab, .inr ⟨hν, by
          simp only [AlgHom.toRingHom_eq_coe, ne_eq, RingHom.coe_coe, map_sub, map_mul,
            algHom_C, algebraMap_eq, rename_X]⟩⟩))).comp
    (Pi.evalRingHom _ (ν ∘ QuiverHecke.sw i))

/-- Relations of `O'H_n` (the `q` of `O' = QuiverHecke.qLocalizedRing F n q I`): `O'` as a
subring, `(T_i - q)(T_i + 1) = 0`, braid, far commutation,
`T_i f - s_i(f) T_i = (q - 1) X_{i+1} (f - s_i f)/(X_{i+1} - X_i)`.
See more: Rouquier, *2-Kac–Moody algebras*, §3.3, prose.
Catalogue: qt-def-the-non-unitary-algebra-o-hn. -/
inductive Localized.Rel : FreeAlgebra F (QuiverHecke.qLocalizedRing F n q I ⊕ Fin (n - 1)) →
    FreeAlgebra F (QuiverHecke.qLocalizedRing F n q I ⊕ Fin (n - 1)) → Prop
  | add (f g) : Rel (ι F (.inl (f + g))) (ι F (.inl f) + ι F (.inl g))
  | mul (f g) : Rel (ι F (.inl (f * g))) (ι F (.inl f) * ι F (.inl g))
  | smul (c : F) (f g : QuiverHecke.qLocalizedRing F n q I) (h : g.1 = c • f.1) :
      Rel (ι F (.inl g)) (c • ι F (.inl f))
  | quad (i) : Rel ((ι F (.inr i) - algebraMap F _ (q.1 : F)) * (ι F (.inr i) + 1)) 0
  | far (i j : Fin (n - 1)) (h : i.1 + 1 < j.1) :
      Rel (ι F (.inr i) * ι F (.inr j)) (ι F (.inr j) * ι F (.inr i))
  | braid (i j : Fin (n - 1)) (h : j.1 = i.1 + 1) : Rel (ι F (.inr i) * ι F (.inr j) *
      ι F (.inr i)) (ι F (.inr j) * ι F (.inr i) * ι F (.inr j))
  | mixed (i) (f f' g : QuiverHecke.qLocalizedRing F n q I) (hf : f'.1 = swapAct F n I q i f.1)
      (hg : algebraMap (MvPolynomial (Fin n) F) _
          (X (QuiverHecke.rgt i) - X (QuiverHecke.lft i)) * g.1 =
        algebraMap (MvPolynomial (Fin n) F) _ (C ((q.1 : F) - 1) * X (QuiverHecke.rgt i)) *
          (f.1 - f'.1)) :
      Rel (ι F (.inr i) * ι F (.inl f) - ι F (.inl f') * ι F (.inr i)) (ι F (.inl g))

/-- The unital algebra presented by `Localized.Rel`.
See more: Rouquier, *2-Kac–Moody algebras*, §3.3, prose.
Catalogue: qt-def-the-non-unitary-algebra-o-hn. -/
abbrev Localized.Hull : Type _ := RingQuot (Localized.Rel F n I q)

/-- The embedding `O' → Hull`, `f ↦ f` (additive and multiplicative by `Rel.add`, `Rel.mul`).
See more: Rouquier, *2-Kac–Moody algebras*, §3.3, prose.
Catalogue: qt-def-the-non-unitary-algebra-o-hn. -/
def Localized.of : QuiverHecke.qLocalizedRing F n q I →ₙ+* Localized.Hull F n I q where
  toFun f := RingQuot.mkAlgHom F (Localized.Rel F n I q) (ι F (.inl f))
  map_mul' f g := by rw [← map_mul]; exact RingQuot.mkAlgHom_rel F (.mul f g)
  map_zero' := by
    have h := RingQuot.mkAlgHom_rel F (Localized.Rel.add (F := F) (n := n) (I := I) (q := q) 0 0)
    rw [map_add, add_zero] at h
    exact left_eq_add.1 h
  map_add' f g := by rw [← map_add]; exact RingQuot.mkAlgHom_rel F (.add f g)

/-- The generator `T_i` (`i < n - 1`) of `Hull`.
See more: Rouquier, *2-Kac–Moody algebras*, §3.3, prose.
Catalogue: qt-def-the-non-unitary-algebra-o-hn. -/
def Localized.T (i : Fin (n - 1)) : Localized.Hull F n I q :=
  RingQuot.mkAlgHom F (Localized.Rel F n I q) (ι F (.inr i))

/-- `O'H_n = O' ⊗ H_n` (one `q ≠ 1` for `O'` and `H_n`): generated non-unitally by `O'` and the
`f T_i` (`f ∈ O'`).
See more: Rouquier, *2-Kac–Moody algebras*, §3.3, prose.
Catalogue: qt-def-the-non-unitary-algebra-o-hn. -/
def localized : NonUnitalSubalgebra F (Localized.Hull F n I q) :=
  NonUnitalAlgebra.adjoin F (Set.range (Localized.of F n I q) ∪
    Set.range fun p : QuiverHecke.qLocalizedRing F n q I × Fin (n - 1) =>
      Localized.of F n I q p.1 * Localized.T F n I q p.2)

end AffineHecke

namespace CategoryTheory.Linear

universe w w' v u

open TensorProduct

/-- `A ⊗_B 𝒜` for `𝒜` `B`-linear (`B → Z(𝒜)`) and `A` a `B`-algebra: the objects
of `𝒜`.
See more: Rouquier, *2-Kac–Moody algebras*, §2.2.1, unnumbered.
Catalogue: qt-con-the-category-a-tensor-b-a-for-b-a-commutative-ring-mapping-t. -/
@[nolint unusedArguments]
structure BaseChange (B : Type w) (A : Type w') (𝒜 : Type u) where
  /-- The object of `𝒜`. -/
  as : 𝒜

variable (B : Type w) [CommRing B] (A : Type w') [Ring A] [Algebra B A] {𝒜 : Type u}
  [Category.{v} 𝒜] [Preadditive 𝒜] [Linear B 𝒜]

/-- Composition `(f ⊗ a, g ⊗ b) ↦ (f ≫ g) ⊗ b a` on `Hom(M, N) ⊗_B A`.
See more: Rouquier, *2-Kac–Moody algebras*, §2.2.1, unnumbered.
Catalogue: qt-con-the-category-a-tensor-b-a-for-b-a-commutative-ring-mapping-t. -/
def BaseChange.comp (X Y Z : 𝒜) :
    (X ⟶ Y) ⊗[B] A →ₗ[B] (Y ⟶ Z) ⊗[B] A →ₗ[B] (X ⟶ Z) ⊗[B] A :=
  curry (map (lift (Linear.comp X Y Z)) (lift (LinearMap.mul B A).flip) ∘ₗ
    (tensorTensorTensorComm B _ _ _ _).toLinearMap)

/-- `Hom_{A ⊗_B 𝒜}(M, N) = Hom_𝒜(M, N) ⊗_B A`.
See more: Rouquier, *2-Kac–Moody algebras*, §2.2.1, unnumbered.
Catalogue: qt-con-the-category-a-tensor-b-a-for-b-a-commutative-ring-mapping-t. -/
instance : Category.{max v w'} (BaseChange B A 𝒜) where
  Hom M N := (M.as ⟶ N.as) ⊗[B] A
  id M := 𝟙 M.as ⊗ₜ 1
  comp f g := BaseChange.comp B A _ _ _ f g
  id_comp {X Y} f := by
    change BaseChange.comp B A X.as X.as Y.as (𝟙 X.as ⊗ₜ 1) f = f
    induction f using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul g a =>
      simp only [BaseChange.comp, curry_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, tensorTensorTensorComm_tmul, map_tmul, lift.tmul, comp_apply,
        leftComp_apply, Category.id_comp, LinearMap.flip_apply, LinearMap.mul_apply_apply, mul_one]
    | add x y hx hy => rw [map_add, hx, hy]
  comp_id {X Y} f := by
    change BaseChange.comp B A X.as Y.as Y.as f (𝟙 Y.as ⊗ₜ 1) = f
    induction f using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul g a =>
      simp only [BaseChange.comp, curry_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, tensorTensorTensorComm_tmul, map_tmul, lift.tmul, comp_apply,
        leftComp_apply, Category.comp_id, LinearMap.flip_apply, LinearMap.mul_apply_apply, one_mul]
    | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
  assoc {W X Y Z} f g h := by
    change BaseChange.comp B A W.as Y.as Z.as (BaseChange.comp B A W.as X.as Y.as f g) h =
      BaseChange.comp B A W.as X.as Z.as f (BaseChange.comp B A X.as Y.as Z.as g h)
    induction f using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul f a =>
      induction g using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | tmul g b =>
        induction h using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul h c =>
          simp only [BaseChange.comp, curry_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
            Function.comp_apply, tensorTensorTensorComm_tmul, map_tmul, lift.tmul, comp_apply,
            leftComp_apply, LinearMap.flip_apply, LinearMap.mul_apply_apply, Category.assoc,
            mul_assoc]

/-- `A ⊗_B 𝒜` is preadditive: composition is bilinear.
See more: Rouquier, *2-Kac–Moody algebras*, §2.2.1, unnumbered.
Catalogue: qt-con-the-category-a-tensor-b-a-for-b-a-commutative-ring-mapping-t. -/
instance : Preadditive (BaseChange B A 𝒜) where
  homGroup M N := inferInstanceAs (AddCommGroup ((M.as ⟶ N.as) ⊗[B] A))
  add_comp X Y Z f f' g := LinearMap.map_add₂ (BaseChange.comp B A X.as Y.as Z.as) f f' g
  comp_add X Y Z f g g' := (BaseChange.comp B A X.as Y.as Z.as f).map_add g g'

end CategoryTheory.Linear
