/-
Tests for the monomials of the specialised De Concini–Kac form.
-/
import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization
import Canon.Published3.QuantumGroup.SpecialisationPBW
import Canon.QuantumGroup.Triangular

/-!
# Tests for the monomials of the specialised form

Let `ζ` be a primitive `l`-th root of unity, `l > 1` odd and prime to the symmetrizers, and let `w`
be a reduced word of the longest element.

* The monomials `F^m K_μ E^n` are a basis of `U_ζ`, and those in the `E_β` alone of `U_ζ⁺`.
* The coordinates of the `l`-centre take the variables to the `l`-th powers of the root vectors and
  of the `K_i`, and they are an isomorphism of algebras onto the `l`-centre.
-/

namespace Published3.deConciniKacSpecialization

open QuantumGroup QuantumGroup.Uq.deConciniKacSpecialization

section Values

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)

theorem E_mem_posPart (i : I) : E k C ζ i ∈ posPart k C ζ :=
  Algebra.subset_adjoin ⟨i, rfl⟩

/-- A homomorphism from a quantum group that preserves the `E_i` takes the positive part of the
quantum group onto that of the specialised form. -/
theorem map_posPart {Λ : Type*} [AddCommGroup Λ] (q : kˣ) (R : LatticeDatum C Λ)
    (f : Uq k q R →ₐ[k] Uq.deConciniKacSpecialization k C ζ)
    (hf : ∀ i, f (Uq.E k q R i) = E k C ζ i) : (Uq.posPart k q R).map f = posPart k C ζ := by
  rw [Uq.posPart, posPart, AlgHom.map_adjoin, ← Set.range_comp]
  exact congrArg (fun g => Algebra.adjoin k (Set.range g)) (funext hf)

variable [DecidableEq I] (w : List I)

theorem prod_ofFn_single {A : Type*} [Monoid A] {t : ℕ} (x : Fin t → A) (r : Fin t) (n : ℕ) :
    (List.ofFn fun s => x s ^ (Pi.single r n : Fin t → ℕ) s).prod = x r ^ n := by
  rw [OrderedMonomial.prod_ofFn_eq_of_ne _ r fun s hs => by rw [Pi.single_eq_of_ne hs, pow_zero],
    Pi.single_eq_same]

theorem prod_ofFn_zero {A : Type*} [Monoid A] {t : ℕ} (x : Fin t → A) :
    (List.ofFn fun s => x s ^ (0 : Fin t → ℕ) s).prod = 1 :=
  List.prod_eq_one (by simp)

/-- The monomials with one factor are the root vectors and the elements of the torus. -/
theorem pbwMonomial_single (r : Fin w.length) (n : ℕ) (μ : I →₀ ℤ) :
    pbwMonomial k C ζ w (Pi.single r n) 0 0 = negRootVector k C ζ w r ^ n ∧
      pbwMonomial k C ζ w 0 μ 0 = K k C ζ μ ∧
        pbwMonomial k C ζ w 0 0 (Pi.single r n) = posRootVector k C ζ w r ^ n := by
  simp only [pbwMonomial, prod_ofFn_single, prod_ofFn_zero, (K_relations k C ζ).1, one_mul, mul_one,
    and_self]

theorem lCenterCoordinates_single (l : ℕ)
    (s : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) (a : k) :
    lCenterCoordinates k C ζ w l (AddMonoidAlgebra.single s a) =
      a • pbwMonomial k C ζ w (l • s.1) (l • s.2.1) (l • s.2.2) :=
  Finsupp.linearCombination_single ..

/-- The coordinates are the `l`-th powers of the root vectors and of the `K_i`. -/
theorem lCenterCoordinates_variables (l : ℕ) (r : Fin w.length) (i : I) :
    lCenterCoordinates k C ζ w l (AddMonoidAlgebra.single (Pi.single r 1, 0, 0) 1) =
        negRootVector k C ζ w r ^ l ∧
      lCenterCoordinates k C ζ w l (AddMonoidAlgebra.single (0, Finsupp.single i 1, 0) 1) =
        K k C ζ (Finsupp.single i 1) ^ l ∧
      lCenterCoordinates k C ζ w l (AddMonoidAlgebra.single (0, 0, Pi.single r 1) 1) =
        posRootVector k C ζ w r ^ l := by
  have hK : ∀ n : ℕ, K k C ζ (n • Finsupp.single i 1) = K k C ζ (Finsupp.single i 1) ^ n := by
    intro n
    induction n with
    | zero => rw [zero_smul, pow_zero, (K_relations k C ζ).1]
    | succ n ih => rw [succ_nsmul, ← (K_relations k C ζ).2, ih, pow_succ]
  simp only [lCenterCoordinates_single, one_smul, smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one,
    (pbwMonomial_single k C ζ w r l (l • Finsupp.single i 1)).1,
    (pbwMonomial_single k C ζ w r l (l • Finsupp.single i 1)).2.1,
    (pbwMonomial_single k C ζ w r l (l • Finsupp.single i 1)).2.2, hK, and_self]

end Values

/-- For quantum `sl₂` the element `K` is not in the positive part. -/
theorem sl2_K_notMem_posPart : K ℚ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero)
    (Finsupp.single 0 1) ∉ posPart ℚ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero) := by
  intro h
  have hc : posPart ℚ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero) ≤ Subalgebra.centralizer ℚ
      {E ℚ (CartanDatum.typeA 1) (Units.mk0 2 two_ne_zero) 0} := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]
    exact Set.mem_centralizer_iff.2 fun x hx => by rw [Set.mem_singleton_iff.1 hx]
  have h₁ := Set.mem_centralizer_iff.1 (hc h) _ rfl
  obtain ⟨g, hE, hK⟩ := exists_sl2_rep ℚ (Units.mk0 2 two_ne_zero)
  have h₂ := congrFun (congrFun (congrArg g h₁) 0) 1
  rw [map_mul, map_mul, hE, hK] at h₂
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h₂

theorem prod_ofFn_smul {k A : Type*} [Field k] [Ring A] [Algebra k A] {t : ℕ} (c : Fin t → k)
    (x : Fin t → A) :
    (List.ofFn fun r => c r • x r).prod = (∏ r, c r) • (List.ofFn x).prod := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      smul_mul_smul_comm]

/-- The homomorphism of a monoid algebra that multiplies the first coordinates by scalars. -/
noncomputable def rescaleHom {k M : Type*} [Field k] [AddCommMonoid M] {t : ℕ} (c : Fin t → k) :
    AddMonoidAlgebra k ((Fin t → ℕ) × M) →ₐ[k] AddMonoidAlgebra k ((Fin t → ℕ) × M) :=
  let χ : Multiplicative ((Fin t → ℕ) × M) →* AddMonoidAlgebra k ((Fin t → ℕ) × M) :=
    { toFun s := .single s.toAdd (∏ r, c r ^ s.toAdd.1 r)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' s s' := by
        simp [AddMonoidAlgebra.single_mul_single, pow_add, Finset.prod_mul_distrib] }
  AddMonoidAlgebra.lift k _ _ χ

theorem rescaleHom_single {k M : Type*} [Field k] [AddCommMonoid M] {t : ℕ} (c : Fin t → k)
    (s : (Fin t → ℕ) × M) (a : k) :
    rescaleHom c (.single s a) = .single s (a * ∏ r, c r ^ s.1 r) := by
  simp [rescaleHom, AddMonoidAlgebra.lift_single]

theorem rescaleHom_comp {k M : Type*} [Field k] [AddCommMonoid M] {t : ℕ} {c c' : Fin t → k}
    (h : ∀ r, c' r * c r = 1) : (rescaleHom (M := M) c).comp (rescaleHom c') = .id k _ := by
  refine AlgHom.ext fun x => ?_
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single s a =>
    rw [AlgHom.comp_apply, rescaleHom_single, rescaleHom_single, mul_assoc,
      ← Finset.prod_mul_distrib, Finset.prod_eq_one fun r _ => by rw [← mul_pow, h, one_pow],
      mul_one, AlgHom.id_apply]

/-- For nonzero scalars it is an isomorphism. -/
noncomputable def rescale {k M : Type*} [Field k] [AddCommMonoid M] {t : ℕ} (c : Fin t → k)
    (hc : ∀ r, c r ≠ 0) :
    AddMonoidAlgebra k ((Fin t → ℕ) × M) ≃ₐ[k] AddMonoidAlgebra k ((Fin t → ℕ) × M) :=
  .ofAlgHom (rescaleHom c) (rescaleHom c⁻¹) (rescaleHom_comp fun r => inv_mul_cancel₀ (hc r))
    (rescaleHom_comp fun r => mul_inv_cancel₀ (hc r))

section RootOfUnity

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}
  {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l) {w : List I} (hw : C.IsLongestWord w)
include hl hodd hd hζ

/-- Up to nonzero factors the monomials are those in which `F_β` is the image of `E_β` under the
Chevalley involution. -/
theorem exists_pbwMonomial_eq_smul : ∃ c : Fin w.length → k, (∀ r, c r ≠ 0) ∧
    ∀ m μ n, pbwMonomial k C ζ w m μ n = (∏ r, c r ^ m r) •
      Uq.specMonomial hC (Uq.isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hw (m, μ, n) := by
  choose c hc hF using Uq.exists_negRootVector_eq_smul hC
    (Uq.isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) w
  refine ⟨c, hc, fun m μ n => ?_⟩
  rw [Uq.specMonomial_eq_mul, map_list_prod, List.map_ofFn, pbwMonomial, ← smul_mul_assoc,
    ← smul_mul_assoc, ← prod_ofFn_smul]
  simp only [hF, smul_pow, Function.comp_apply, map_pow]

/-- **The monomials are a basis of `U_ζ`.** -/
theorem exists_basis_pbwMonomial (hC : C.IsFiniteType) (hw : C.IsLongestWord w) :
    ∃ b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
      (Uq.deConciniKacSpecialization k C ζ), ∀ m μ n, b (m, μ, n) = pbwMonomial k C ζ w m μ n := by
  obtain ⟨c, hc, h⟩ := exists_pbwMonomial_eq_smul hC hl hodd hd hζ hw
  obtain ⟨b, hb⟩ := Uq.exists_basis_specMonomial hC
    (Uq.isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hw
  refine ⟨b.isUnitSMul (w := fun s => ∏ r, c r ^ s.1 r) fun s =>
    (Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (hc r)).isUnit, fun m μ n => ?_⟩
  rw [Module.Basis.isUnitSMul_apply, hb, h]

/-- The positive part is spanned by the monomials in the root vectors `E_β`. -/
theorem posPart_eq_span (hC : C.IsFiniteType) (hw : C.IsLongestWord w) :
    Subalgebra.toSubmodule (posPart k C ζ) =
      Submodule.span k (Set.range fun n => pbwMonomial k C ζ w 0 0 n) := by
  obtain ⟨c, hc, h⟩ := exists_pbwMonomial_eq_smul hC hl hodd hd hζ hw
  refine (Uq.adjoin_E_eq_span_specMonomial hC
    (Uq.isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hw).trans ?_
  simp [h]

/-- **The `l`-th powers are coordinates of the `l`-centre**: the map of the coordinates is an
isomorphism of algebras onto it. -/
theorem exists_algEquiv_lCenterCoordinates (hC : C.IsFiniteType) (hw : C.IsLongestWord w) :
    ∃ e : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ≃ₐ[k]
        lCenter k C ζ w l,
      ∀ x, (e x : Uq.deConciniKacSpecialization k C ζ) = lCenterCoordinates k C ζ w l x := by
  obtain ⟨c, hc, h⟩ := exists_pbwMonomial_eq_smul hC hl hodd hd hζ hw
  obtain ⟨e, he⟩ := Uq.exists_algEquiv_lCenter hC hl hodd hd hζ hw
  refine ⟨(rescale (fun r => c r ^ l) fun r => pow_ne_zero _ (hc r)).trans e, fun x => ?_⟩
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, ← hx, ← hy]; rfl
  | single s a =>
    rw [lCenterCoordinates_single, h, AlgEquiv.trans_apply]
    refine (congrArg (fun z => (e z : Uq.deConciniKacSpecialization k C ζ))
      (rescaleHom_single _ s a)).trans ?_
    rw [he, ← smul_smul]
    congr 2
    exact Finset.prod_congr rfl fun r _ => (pow_mul _ _ _).symm

end RootOfUnity

end Published3.deConciniKacSpecialization
