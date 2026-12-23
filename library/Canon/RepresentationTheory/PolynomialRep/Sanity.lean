/-
Tests for polynomial representations of a monoid of matrices and for the vector
representation.
-/
import Canon.Lemmas.PolynomialRep.Basic
import Canon.RepresentationTheory.ExteriorPower
import Canon.RepresentationTheory.PolynomialRep
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Irreducible

namespace FDRep

open CategoryTheory MonoidalCategory

section

universe u v

variable {k : Type u} [Field k] {G : Type v} [Monoid G] {n : Type} [Fintype n] [DecidableEq n]

/-! ### The vector representation -/

/-- In the vector representation an element acts on a column vector by its matrix. -/
theorem vector_ρ_apply (ι : G →* Matrix n n k) (g : G) (v : n → k) :
    (vector ι).ρ g v = (ι g).mulVec v :=
  rfl

/-- The dimension of the vector representation is the size of the matrices. -/
theorem finrank_vector (ι : G →* Matrix n n k) :
    Module.finrank k (vector ι) = Fintype.card n :=
  Module.finrank_fintype_fun_eq_card k

/-- The vector representation of the orthogonal group `O(N)` has dimension `N`. -/
theorem finrank_vector_orthogonalGroup (N : ℕ) :
    Module.finrank ℂ (vector (Matrix.orthogonalGroup (Fin N) ℂ).subtype) = N := by
  rw [finrank_vector, Fintype.card_fin]

/-- The vector representation of the symplectic group `Sp(N)` of rank `N` has dimension
`2N`. -/
theorem finrank_vector_symplecticGroup (N : ℕ) :
    Module.finrank ℂ (vector (Matrix.symplecticGroup (Fin N) ℂ).subtype) = 2 * N := by
  rw [finrank_vector, Fintype.card_sum, Fintype.card_fin, two_mul]

/-- The vector representation of all square matrices is not trivial: the zero matrix sends
every vector to zero. -/
theorem vector_ρ_zero (v : n → k) :
    (vector (MonoidHom.id (Matrix n n k))).ρ 0 v = 0 :=
  (vector_ρ_apply (MonoidHom.id (Matrix n n k)) 0 v).trans (Matrix.zero_mulVec v)

/-! ### The top exterior power of the vector representation -/

/-- The top exterior power of the vector representation is the determinant: on the exterior
power of degree the size of the matrices, `g` acts by the determinant of its matrix. -/
theorem exteriorPower_card_vector_ρ (ι : G →* Matrix n n k) (g : G) :
    ((vector ι).exteriorPower (Fintype.card n)).ρ g = (ι g).det • LinearMap.id := by
  have h := _root_.exteriorPower.map_finrank_eq_det_smul (k := k) (V := n → k)
    (Matrix.toLin' (ι g))
  rw [Module.finrank_fintype_fun_eq_card, LinearMap.det_toLin'] at h
  exact h

/-- The top exterior power of the vector representation of the orthogonal group `O(N)` is a
character with values `1` and `-1`. -/
theorem exteriorPower_vector_orthogonalGroup_ρ (N : ℕ) (g : Matrix.orthogonalGroup (Fin N) k) :
    ((vector (Matrix.orthogonalGroup (Fin N) k).subtype).exteriorPower N).ρ g = LinearMap.id ∨
      ((vector (Matrix.orthogonalGroup (Fin N) k).subtype).exteriorPower N).ρ g =
        -LinearMap.id := by
  have h := exteriorPower_card_vector_ρ (Matrix.orthogonalGroup (Fin N) k).subtype g
  rw [Fintype.card_fin] at h
  have hdet : (g : Matrix (Fin N) (Fin N) k).det * (g : Matrix (Fin N) (Fin N) k).det = 1 := by
    have hg := (Matrix.mem_orthogonalGroup_iff (Fin N) k).mp g.2
    have := congrArg Matrix.det hg
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  rcases mul_self_eq_one_iff.mp hdet with h1 | h1
  · left
    rw [h]
    show (g : Matrix (Fin N) (Fin N) k).det • LinearMap.id = LinearMap.id
    rw [h1, one_smul]
  · right
    rw [h]
    show (g : Matrix (Fin N) (Fin N) k).det • LinearMap.id = -LinearMap.id
    rw [h1, neg_one_smul]

/-- The top exterior power of the vector representation of the special linear group is
trivial. For `SL(2)` this is the summand `V_0` of `V_1 ⊗ V_1` in the Clebsch–Gordan rule. -/
theorem exteriorPower_vector_specialLinearGroup_ρ (g : Matrix.SpecialLinearGroup n k) :
    ((vector ((Units.coeHom (Matrix n n k)).comp
      Matrix.SpecialLinearGroup.toGL)).exteriorPower (Fintype.card n)).ρ g = LinearMap.id := by
  rw [exteriorPower_card_vector_ρ]
  show (g : Matrix n n k).det • LinearMap.id = LinearMap.id
  rw [g.det_coe, one_smul]

/-! ### Polynomial representations: examples and closure properties -/

variable [Infinite k]

/-- The vector representation is polynomial: its matrix coefficients are linear in the
matrix entries. -/
theorem vector_isPolynomial (ι : G →* Matrix n n k) : IsPolynomial ι (vector ι) :=
  fun v φ => PolynomialRep.polyCoeff_mulVec (⇑ι) v φ

/-- The trivial representation is polynomial: its matrix coefficients are constant. -/
theorem unit_isPolynomial (ι : G →* Matrix n n k) : IsPolynomial ι (𝟙_ (FDRep k G)) :=
  fun v φ => PolynomialRep.polyCoeff_id v φ

/-- The tensor product of two polynomial representations is polynomial. -/
theorem tensor_isPolynomial (ι : G →* Matrix n n k) {V W : FDRep k G}
    (hV : IsPolynomial ι V) (hW : IsPolynomial ι W) : IsPolynomial ι (V ⊗ W) :=
  fun x φ => PolynomialRep.polyCoeff_tensor (fun g => V.ρ g) (fun g => W.ρ g) hV hW x φ

/-- The tensor square of the vector representation is polynomial. -/
theorem vector_tensor_vector_isPolynomial (ι : G →* Matrix n n k) :
    IsPolynomial ι (vector ι ⊗ vector ι) :=
  tensor_isPolynomial ι (vector_isPolynomial ι) (vector_isPolynomial ι)

/-- A representation that maps onto another one by a morphism is polynomial only if the
image is: quotients of polynomial representations are polynomial. -/
theorem isPolynomial_of_hom_surjective (ι : G →* Matrix n n k) {V W : FDRep k G} (f : V ⟶ W)
    (hf : Function.Surjective f.hom.hom.hom) (hV : IsPolynomial ι V) : IsPolynomial ι W :=
  fun w φ => PolynomialRep.polyCoeff_of_surjective (fun g => V.ρ g) (fun g => W.ρ g)
    f.hom.hom.hom hf (fun g v => PolynomialRep.fdRep_hom_apply_ρ f g v) hV w φ

/-- Subrepresentations of polynomial representations are polynomial. -/
theorem isPolynomial_of_hom_injective (ι : G →* Matrix n n k) {V W : FDRep k G} (f : V ⟶ W)
    (hf : Function.Injective f.hom.hom.hom) (hW : IsPolynomial ι W) : IsPolynomial ι V :=
  fun v φ => PolynomialRep.polyCoeff_of_injective (fun g => W.ρ g) (fun g => V.ρ g)
    f.hom.hom.hom hf (fun g v => PolynomialRep.fdRep_hom_apply_ρ f g v) hW v φ

/-- Being polynomial is invariant under isomorphism of representations. -/
theorem isPolynomial_iff_of_iso (ι : G →* Matrix n n k) {V W : FDRep k G} (e : V ≅ W) :
    IsPolynomial ι V ↔ IsPolynomial ι W :=
  ⟨isPolynomial_of_hom_surjective ι e.hom (PolynomialRep.fdRep_iso_hom_surjective e),
    isPolynomial_of_hom_surjective ι e.inv (PolynomialRep.fdRep_iso_hom_surjective e.symm)⟩

/-- The one-dimensional representation on which `g` acts by the determinant of its matrix. -/
noncomputable def detCharacter (ι : G →* Matrix n n k) : FDRep k G :=
  FDRep.of (V := k)
    ((algebraMap k (Module.End k k) : k →* Module.End k k).comp (Matrix.detMonoidHom.comp ι))

/-- The determinant is a polynomial representation. -/
theorem detCharacter_isPolynomial (ι : G →* Matrix n n k) : IsPolynomial ι (detCharacter ι) := by
  intro v φ
  obtain ⟨p, hp⟩ := PolynomialRep.polyFun_mul (PolynomialRep.polyFun_det (⇑ι))
    (PolynomialRep.polyFun_const (⇑ι) (φ v))
  refine ⟨p, fun g => ?_⟩
  rw [← hp]
  exact map_smul φ ((ι g).det) v

end

/-! ### The multiplicative group: polynomial and non-polynomial characters -/

section

universe u

variable (k : Type u) [Field k]

/-- The multiplicative group of a field as the group of invertible `1 × 1` matrices. -/
noncomputable def scalarHom : kˣ →* Matrix (Fin 1) (Fin 1) k :=
  (Matrix.scalar (Fin 1) : k →+* Matrix (Fin 1) (Fin 1) k).toMonoidHom.comp (Units.coeHom k)

/-- The character `u ↦ u ^ m` of the multiplicative group, for an integer `m`. -/
noncomputable def powCharacter (m : ℤ) : FDRep k kˣ :=
  FDRep.of (V := k)
    ((algebraMap k (Module.End k k) : k →* Module.End k k).comp
      ((Units.coeHom k).comp (zpowGroupHom m)))

/-- The characters `u ↦ u ^ m` with `m ≥ 0` of the multiplicative group are polynomial. -/
theorem powCharacter_isPolynomial [Infinite k] (m : ℕ) : IsPolynomial (scalarHom k) (powCharacter k m) := by
  intro v φ
  obtain ⟨p, hp⟩ := PolynomialRep.polyFun_mul
    (PolynomialRep.polyFun_prod (ι := ⇑(scalarHom k)) (Finset.range m)
      (fun _ u => scalarHom k u 0 0) fun _ _ => PolynomialRep.polyFun_entry _ 0 0)
    (PolynomialRep.polyFun_const (⇑(scalarHom k)) (φ v))
  refine ⟨p, fun u => ?_⟩
  rw [← hp, Finset.prod_const, Finset.card_range]
  have h1 : scalarHom k u 0 0 = (u : k) := by simp [scalarHom]
  rw [h1]
  have h2 : (powCharacter k m).ρ u v = ((u : k) ^ m) • v := by
    show ((((u ^ (m : ℤ) : kˣ) : k)) • (LinearMap.id : k →ₗ[k] k)) v = _
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  rw [h2, map_smul, smul_eq_mul]

/-- The inverse character `u ↦ u⁻¹` of the multiplicative group is not
polynomial: the inverse is not a polynomial function of `u`. -/
theorem not_isPolynomial_powCharacter_neg_one [Infinite k] :
    ¬ IsPolynomial (scalarHom k) (powCharacter k (-1)) := by
  intro h
  obtain ⟨p, hp⟩ := h (1 : k) LinearMap.id
  refine PolynomialRep.not_polyFun_inv p fun u => ?_
  have h1 : Function.uncurry (scalarHom k u) = fun _ => (u : k) := by
    funext ij
    obtain ⟨i, j⟩ := ij
    simp [scalarHom, Subsingleton.elim i j, Function.uncurry]
  rw [← h1, ← hp u]
  show ((u⁻¹ : kˣ) : k) = ((((u ^ (-1 : ℤ) : kˣ) : k)) • (LinearMap.id : k →ₗ[k] k)) 1
  simp

end

/-! ### Polynomial and algebraic representations of a group of matrices -/

section

universe u v

variable {k : Type u} [Field k] {G : Type v} [Group G] {n : Type} [Fintype n] [DecidableEq n]

/-- A finite-dimensional representation of a group `G` of matrices is **algebraic** when every
matrix coefficient is a polynomial in the entries of the matrix `ι g` and of its inverse
`ι g⁻¹`. -/
def IsAlgebraic (ι : G →* Matrix n n k) : ObjectProperty (FDRep k G) := fun V =>
  ∀ (v : V) (φ : V →ₗ[k] k), ∃ p : MvPolynomial ((n × n) ⊕ (n × n)) k, ∀ g : G,
    φ (V.ρ g v) =
      MvPolynomial.eval (Sum.elim (Function.uncurry (ι g)) (Function.uncurry (ι g⁻¹))) p

variable [Infinite k]

/-- A polynomial representation of a group of matrices is algebraic. -/
theorem IsPolynomial.isAlgebraic {ι : G →* Matrix n n k} {V : FDRep k G}
    (h : IsPolynomial ι V) : IsAlgebraic ι V := by
  intro v φ
  obtain ⟨p, hp⟩ := h v φ
  refine ⟨MvPolynomial.rename Sum.inl p, fun g => ?_⟩
  rw [hp g, MvPolynomial.eval_rename]
  rfl

/-- On a group of matrices on which the entries of the inverse are polynomials in the matrix
entries, the algebraic representations are the polynomial ones. -/
theorem isAlgebraic_iff_isPolynomial {ι : G →* Matrix n n k}
    (hinv : ∀ i j, ∃ q : MvPolynomial (n × n) k, ∀ g : G,
      ι g⁻¹ i j = MvPolynomial.eval (Function.uncurry (ι g)) q) (V : FDRep k G) :
    IsAlgebraic ι V ↔ IsPolynomial ι V := by
  refine ⟨fun h v φ => ?_, IsPolynomial.isAlgebraic⟩
  obtain ⟨p, hp⟩ := h v φ
  choose q hq using hinv
  refine ⟨MvPolynomial.bind₁ (Sum.elim (fun ij => MvPolynomial.X ij) fun ij => q ij.1 ij.2) p,
    fun g => ?_⟩
  rw [hp g]
  refine (congrArg (fun f => MvPolynomial.eval f p) (funext fun x => ?_)).trans
    (MvPolynomial.eval₂Hom_bind₁ (RingHom.id k) _ _ p).symm
  cases x with
  | inl ij => exact (MvPolynomial.eval_X (f := Function.uncurry (ι g)) ij).symm
  | inr ij => exact hq ij.1 ij.2 g

/-- For the orthogonal group `O(N)` the algebraic representations are the polynomial ones:
the inverse of an orthogonal matrix is its transpose. -/
theorem isAlgebraic_orthogonalGroup_iff (N : ℕ)
    (V : FDRep k (Matrix.orthogonalGroup (Fin N) k)) :
    IsAlgebraic (Matrix.orthogonalGroup (Fin N) k).subtype V ↔
      IsPolynomial (Matrix.orthogonalGroup (Fin N) k).subtype V := by
  refine isAlgebraic_iff_isPolynomial (fun i j => ?_) V
  obtain ⟨q, hq⟩ := PolynomialRep.polyFun_entry
    (⇑(Matrix.orthogonalGroup (Fin N) k).subtype) j i
  refine ⟨q, fun g => ?_⟩
  rw [← hq g]
  rfl

/-- For the symplectic group `Sp(N)` the algebraic representations are the polynomial ones:
the inverse of a symplectic matrix `A` is `-J Aᵀ J`. -/
theorem isAlgebraic_symplecticGroup_iff (N : ℕ)
    (V : FDRep k (Matrix.symplecticGroup (Fin N) k)) :
    IsAlgebraic (Matrix.symplecticGroup (Fin N) k).subtype V ↔
      IsPolynomial (Matrix.symplecticGroup (Fin N) k).subtype V := by
  refine isAlgebraic_iff_isPolynomial (fun i j => ?_) V
  obtain ⟨q, hq⟩ := PolynomialRep.polyFun_sum
    (ι := ⇑(Matrix.symplecticGroup (Fin N) k).subtype) Finset.univ
    (fun b g => (∑ a, (-Matrix.J (Fin N) k) i a * (g : Matrix _ _ k) b a) *
      Matrix.J (Fin N) k b j)
    fun b _ => PolynomialRep.polyFun_mul
      (PolynomialRep.polyFun_sum (ι := ⇑(Matrix.symplecticGroup (Fin N) k).subtype) Finset.univ
        (fun a g => (-Matrix.J (Fin N) k) i a * (g : Matrix _ _ k) b a)
        fun a _ => PolynomialRep.polyFun_mul (PolynomialRep.polyFun_const _ _)
          (PolynomialRep.polyFun_entry _ b a))
      (PolynomialRep.polyFun_const _ _)
  refine ⟨q, fun g => ?_⟩
  rw [← hq g]
  show ((g⁻¹ : Matrix.symplecticGroup (Fin N) k) : Matrix _ _ k) i j = _
  rw [SymplecticGroup.coe_inv, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply]
  rfl

/-- For the special linear group the algebraic representations are the polynomial ones: the
inverse of a matrix of determinant one is its adjugate. -/
theorem isAlgebraic_specialLinearGroup_iff (V : FDRep k (Matrix.SpecialLinearGroup n k)) :
    IsAlgebraic ((Units.coeHom (Matrix n n k)).comp Matrix.SpecialLinearGroup.toGL) V ↔
      IsPolynomial ((Units.coeHom (Matrix n n k)).comp Matrix.SpecialLinearGroup.toGL) V := by
  refine isAlgebraic_iff_isPolynomial (fun i j => ?_) V
  obtain ⟨p, hp⟩ := PolynomialRep.polyFun_sum
    (ι := ⇑((Units.coeHom (Matrix n n k)).comp Matrix.SpecialLinearGroup.toGL)) Finset.univ
    (fun (σ : Equiv.Perm n) g => ((Equiv.Perm.sign σ : ℤ) : k) *
      ∏ a, ((g : Matrix n n k).updateRow j (Pi.single i 1)) (σ a) a) fun σ _ =>
      PolynomialRep.polyFun_mul (PolynomialRep.polyFun_const _ _)
        (PolynomialRep.polyFun_prod Finset.univ _ fun a _ => by
          by_cases h : σ a = j
          · simp only [Matrix.updateRow_apply, h, if_true]
            exact PolynomialRep.polyFun_const _ _
          · simp only [Matrix.updateRow_apply, h, if_false]
            exact PolynomialRep.polyFun_entry _ (σ a) a)
  refine ⟨p, fun g => ?_⟩
  rw [← hp g]
  show ((g⁻¹ : Matrix.SpecialLinearGroup n k) : Matrix n n k) i j = _
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]

end

section

universe u

variable (k : Type u) [Field k]

/-- Every character `u ↦ u ^ m` of the multiplicative group, for an integer `m`, is
algebraic. -/
theorem powCharacter_isAlgebraic (m : ℤ) : IsAlgebraic (scalarHom k) (powCharacter k m) := by
  intro v φ
  have hρ : ∀ u : kˣ, φ ((powCharacter k m).ρ u v) = ((u ^ m : kˣ) : k) * φ v := fun u =>
    map_smul φ ((u ^ m : kˣ) : k) v
  have h0 : ∀ u : kˣ, scalarHom k u 0 0 = (u : k) := fun u => by simp [scalarHom]
  rcases Int.eq_nat_or_neg m with ⟨a, rfl | rfl⟩
  · refine ⟨MvPolynomial.X (Sum.inl (0, 0)) ^ a * MvPolynomial.C (φ v), fun u => ?_⟩
    rw [hρ, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, zpow_natCast,
      Units.val_pow_eq_pow_val]
    show _ = scalarHom k u 0 0 ^ a * φ v
    rw [h0]
  · refine ⟨MvPolynomial.X (Sum.inr (0, 0)) ^ a * MvPolynomial.C (φ v), fun u => ?_⟩
    rw [hρ, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, zpow_neg, zpow_natCast,
      ← inv_pow, Units.val_pow_eq_pow_val]
    show _ = scalarHom k u⁻¹ 0 0 ^ a * φ v
    rw [h0]

/-- Over an infinite field the inverse character of the multiplicative group is algebraic and
not polynomial: on the group of invertible `1 × 1` matrices the two notions differ. -/
theorem powCharacter_neg_one_isAlgebraic_and_not_isPolynomial [Infinite k] :
    IsAlgebraic (scalarHom k) (powCharacter k (-1)) ∧
      ¬ IsPolynomial (scalarHom k) (powCharacter k (-1)) :=
  ⟨powCharacter_isAlgebraic k (-1), not_isPolynomial_powCharacter_neg_one k⟩

end

/-! ### Finite and infinite fields -/

section

universe u v

variable {k : Type u} [Field k] {G : Type v} [Monoid G] {n : Type} [Fintype n] [DecidableEq n]

/-- **Why the field is infinite.**  Over a finite field the matrix coefficients of every
representation of every monoid of matrices are polynomials in the entries. -/
theorem exists_eval_eq_of_finite [Finite k] {ι : G →* Matrix n n k} (hι : Function.Injective ι)
    (V : FDRep k G) (v : V) (φ : V →ₗ[k] k) :
    ∃ p : MvPolynomial (n × n) k, ∀ g : G,
      φ (V.ρ g v) = MvPolynomial.eval (Function.uncurry (ι g)) p := by
  have := Fintype.ofFinite k
  have hι' : Function.Injective fun g => Function.uncurry (ι g) := fun g h hgh =>
    hι (Function.uncurry_injective hgh)
  obtain ⟨p, -, hp⟩ := (MvPolynomial.map_restrict_dom_evalₗ k (n × n)).symm ▸
    Submodule.mem_top (x := Function.extend (fun g => Function.uncurry (ι g))
      (fun g => φ (V.ρ g v)) 0)
  exact ⟨p, fun g => (hι'.extend_apply _ _ g).symm.trans (congrFun hp _).symm⟩

/-- Over an infinite field the matrix coefficients of a polynomial representation of the general
linear group are polynomials in the entries in one way only. -/
theorem existsUnique_eval_eq_of_isPolynomial [Infinite k]
    {V : FDRep k (Matrix.GeneralLinearGroup n k)}
    (h : IsPolynomial (Units.coeHom (Matrix n n k)) V) (v : V) (φ : V →ₗ[k] k) :
    ∃! p : MvPolynomial (n × n) k, ∀ g : Matrix.GeneralLinearGroup n k,
      φ (V.ρ g v) = MvPolynomial.eval (Function.uncurry (g : Matrix n n k)) p := by
  obtain ⟨p, hp⟩ := h v φ
  refine ⟨p, hp, fun q hq => sub_eq_zero.1 ((mul_eq_zero.1
    (MvPolynomial.funext fun x => ?_)).resolve_right (Matrix.det_mvPolynomialX_ne_zero n k))⟩
  rw [map_mul, map_sub, Matrix.eval_det_mvPolynomialX, map_zero, mul_eq_zero, sub_eq_zero,
    or_iff_not_imp_right]
  exact fun hx => (hq (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hx)).symm.trans (hp _)

/-- Over an algebraically closed field, as in the sources, nothing more is asked of the field. -/
theorem vector_isPolynomial_of_isAlgClosed [IsAlgClosed k] (ι : G →* Matrix n n k) :
    IsPolynomial ι (vector ι) :=
  vector_isPolynomial ι

end

/-! ### The rotations of an equilateral triangle -/

/-- The rotation of order three of an equilateral triangle centred at the origin, in the
basis of the position vectors `v`, `w` of two vertices: it sends `v` to `w` and `w` to the
third vertex `-v - w`. -/
def triangleRotation : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, -1]

/-- The rotation of the triangle has order three. -/
theorem triangleRotation_pow_three : triangleRotation ^ 3 = 1 := by
  simp [triangleRotation, pow_succ, Matrix.one_fin_two]

/-- The defining two-dimensional real representation of the group of rotations of an
equilateral triangle has an endomorphism that is not a scalar, the rotation itself: its
endomorphism algebra is larger than the field of real numbers. -/
theorem exists_hom_vector_triangleRotation :
    ∃ f : vector (Submonoid.powers triangleRotation).subtype ⟶
        vector (Submonoid.powers triangleRotation).subtype,
      ∀ c : ℝ, f ≠ c • 𝟙 (vector (Submonoid.powers triangleRotation).subtype) := by
  have key : ∀ (m : ℕ) (v : Fin 2 → ℝ),
      triangleRotation.mulVec ((triangleRotation ^ m).mulVec v) =
        (triangleRotation ^ m).mulVec (triangleRotation.mulVec v) := fun m v => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ((Commute.refl triangleRotation).pow_right m).eq]
  obtain ⟨F, hF⟩ := PolynomialRep.exists_fdRep_hom
    (V := vector (Submonoid.powers triangleRotation).subtype)
    (W := vector (Submonoid.powers triangleRotation).subtype)
    (Matrix.toLin' triangleRotation) (by
      rintro ⟨g, m, rfl⟩ v
      exact key m v)
  refine ⟨F, fun c hc => ?_⟩
  have hval : (Matrix.toLin' triangleRotation (Pi.single (0 : Fin 2) (1 : ℝ)) : Fin 2 → ℝ) 1 =
      1 := by
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    simp [triangleRotation]
  have h1 : F.hom.hom.hom (Pi.single 0 1) 1 = 1 :=
    (congrFun (LinearMap.congr_fun hF (Pi.single 0 1)) 1).trans hval
  have h2 : F.hom.hom.hom (Pi.single 0 1) 1 = 0 := by
    rw [hc]
    show (c • (Pi.single 0 1 : Fin 2 → ℝ)) 1 = 0
    simp
  rw [h1] at h2
  exact one_ne_zero h2

/-! ### Irreducibility for the orthogonal group -/

section

universe u

variable {k : Type u} [Field k]

/-- The vector representation of the orthogonal group `O(N)`, for `N ≥ 1`, is irreducible
over a field of characteristic not two. -/
theorem isIrreducible_vector_orthogonalGroup (h2 : (2 : k) ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    Representation.IsIrreducible (vector (Matrix.orthogonalGroup (Fin N) k).subtype).ρ := by
  have hnt : Nontrivial (vector (Matrix.orthogonalGroup (Fin N) k).subtype) := by
    refine Module.nontrivial_of_finrank_pos (R := k) ?_
    show 0 < Module.finrank k (Fin N → k)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact hN
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : vector (Matrix.orthogonalGroup (Fin N) k).subtype)
    have hmem : x ∈ (⊤ : Subrepresentation
      (vector (Matrix.orthogonalGroup (Fin N) k).subtype).ρ) := trivial
    rw [← h] at hmem
    exact hx hmem
  · rcases _root_.exteriorPower.eq_bot_or_eq_top_of_orthogonalGroup_one h2 W.toSubmodule
      (fun A hA w hw => W.apply_mem_toSubmodule ⟨A, hA⟩ hw) with h | h
    · left
      exact Subrepresentation.toSubmodule_injective h
    · right
      exact Subrepresentation.toSubmodule_injective h

/-- The vector representation of the symplectic group `Sp(N)`, for `N ≥ 1`, is irreducible. -/
theorem isIrreducible_vector_symplecticGroup {N : ℕ} (hN : 1 ≤ N) :
    Representation.IsIrreducible (vector (Matrix.symplecticGroup (Fin N) k).subtype).ρ := by
  have hnt : Nontrivial (vector (Matrix.symplecticGroup (Fin N) k).subtype) := by
    refine Module.nontrivial_of_finrank_pos (R := k) ?_
    show 0 < Module.finrank k (Fin N ⊕ Fin N → k)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
    omega
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : vector (Matrix.symplecticGroup (Fin N) k).subtype)
    have hmem : x ∈ (⊤ : Subrepresentation
      (vector (Matrix.symplecticGroup (Fin N) k).subtype).ρ) := trivial
    rw [← h] at hmem
    exact hx hmem
  · rcases Matrix.eq_bot_or_eq_top_of_symplecticGroup W.toSubmodule
      (fun A hA w hw => W.apply_mem_toSubmodule ⟨A, hA⟩ hw) with h | h
    · left
      exact Subrepresentation.toSubmodule_injective h
    · right
      exact Subrepresentation.toSubmodule_injective h

end

end FDRep
