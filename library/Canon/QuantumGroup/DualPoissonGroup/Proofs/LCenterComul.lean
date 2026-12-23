/-
The comultiplication of the l-centre in coordinates.
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationComul
import Canon.Lemmas.RingTheory.InfinitesimalTranslation
import Canon.QuantumGroup.DualPoissonGroup.Proofs.PoissonGeneration
import Mathlib.RingTheory.Flat.Basic

/-!
# `Z₀` is a Poisson Hopf subalgebra

As `Z₀` is generated under product and bracket by the `l`-th powers of the generators, its
coproduct lies in `Z₀ ⊗ Z₀`.  In coordinates this is a comultiplication with counit the evaluation
at the identity that respects the bracket, with one tensor factor of the coproduct of a positive
monomial positive and the other a positive monomial times the torus monomial of its degree.

## Main definitions

* `Uq.lCenterComul`: the comultiplication in coordinates.
* `Uq.posShape`: the span of the tensors of that shape.

## Main results

* `Uq.lCenterComul_coassoc`, `Uq.contractRight_aug_lCenterComul`,
  `Uq.contractLeft_aug_lCenterComul`, `Uq.lCenterComul_bracket`: the laws.
* `Uq.lCenterComul_torus`, `Uq.lCenterComul_simple_pos`, `Uq.lCenterComul_simple_neg`: values.
* `Uq.lCenterComul_posMonomial_mem`, `Uq.lCenterComul_negMonomial_mem`: the shapes.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent InfinitesimalTranslation

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} {k : Type v} [Field k] {C : CartanDatum I} {w : List I}

variable (k C w) in
/-- The tensors `x^b ⊗ c^|b| x^b'` of degree `δ`, and their span. -/
def posShape (δ : I →₀ ℤ) :
    Submodule k (AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ⊗[k]
      AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :=
  Submodule.span k {T | ∃ b b', posWeight C w b + posWeight C w b' = δ ∧
    T = posMonomial k w b ⊗ₜ[k] single ((0 : Fin w.length → ℕ), posWeight C w b, b') (1 : k)}

theorem mem_posShape (b b' : Fin w.length → ℕ) :
    posMonomial k w b ⊗ₜ[k] single ((0 : Fin w.length → ℕ), posWeight C w b, b') (1 : k) ∈
      posShape k C w (posWeight C w b + posWeight C w b') :=
  Submodule.subset_span ⟨b, b', rfl, rfl⟩

/-- A positive element of degree `δ` tensor its torus monomial times a positive monomial. -/
theorem tmul_torus_mem_posShape {δ : I →₀ ℤ}
    {g : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    (hg : g ∈ posDegree k C w δ) (b' : Fin w.length → ℕ) :
    g ⊗ₜ[k] single ((0 : Fin w.length → ℕ), δ, b') (1 : k) ∈
      posShape k C w (δ + posWeight C w b') := by
  induction hg using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [TensorProduct.add_tmul]; exact add_mem hx hy
  | smul c x _ hx => rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨b, rfl, rfl⟩ := hx
    exact mem_posShape b b'

/-- A positive monomial tensor its torus monomial times a positive element of degree `δ`. -/
theorem posMonomial_tmul_mem_posShape (b : Fin w.length → ℕ) {δ : I →₀ ℤ}
    {g : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    (hg : g ∈ posDegree k C w δ) :
    posMonomial k w b ⊗ₜ[k]
        (single ((0 : Fin w.length → ℕ), posWeight C w b, (0 : Fin w.length → ℕ)) (1 : k) * g) ∈
      posShape k C w (posWeight C w b + δ) := by
  induction hg using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, TensorProduct.tmul_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, TensorProduct.tmul_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨b', rfl, rfl⟩ := hx
    rw [single_torus_mul_posMonomial]
    exact mem_posShape b b'

/-- The shapes multiply. -/
theorem mul_mem_posShape {δ δ' : I →₀ ℤ}
    {T T' : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ⊗[k]
      AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    (hT : T ∈ posShape k C w δ) (hT' : T' ∈ posShape k C w δ') :
    T * T' ∈ posShape k C w (δ + δ') := by
  have h := Submodule.mul_mem_mul hT hT'
  rw [posShape, posShape, Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨a, a', rfl, rfl⟩, _, ⟨b, b', rfl, rfl⟩, rfl⟩
  show _ * _ ∈ posShape k C w _
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← posMonomial_add, AddMonoidAlgebra.single_mul_single,
    one_mul]
  simp only [Prod.mk_add_mk, add_zero, ← map_add]
  rw [add_add_add_comm a a' b b', map_add]
  exact mem_posShape _ _

/-- The bracket of a Poisson algebra extended to the tensor square, on pure tensors. -/
theorem tensorBracket_tmul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (P : PoissonAlgebra R A) (a b c d : A) :
    P.tensorBracket (a ⊗ₜ b) (c ⊗ₜ d) =
      (a * c) ⊗ₜ P.bracket b d + P.bracket a c ⊗ₜ (b * d) := by
  simp [PoissonAlgebra.tensorBracket]

/-- The bracket with `1` vanishes. -/
theorem bracket_one_left {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (P : PoissonAlgebra R A) (a : A) : P.bracket 1 a = 0 := by
  simpa using P.bracket_skew_and_leibniz.2 1 1 a

variable [Fintype I] [DecidableEq I] {ζ : kˣ}

/-- The coproduct and the Chevalley involution. -/
theorem comulSpec_chevalleySpec (hC : C.IsFiniteType) (hgood : IsGoodValue C ζ)
    (x : deConciniKacSpecialization k C ζ) :
    comulSpec hC hgood (chevalleySpec k C ζ x) =
      Algebra.TensorProduct.comm k _ _
        (Algebra.TensorProduct.map (chevalleySpec k C ζ) (chevalleySpec k C ζ)
          (comulSpec hC hgood x)) := by
  have h : (comulSpec hC hgood).comp (chevalleySpec k C ζ) =
      (Algebra.TensorProduct.comm k _ _).toAlgHom.comp
        ((Algebra.TensorProduct.map (chevalleySpec k C ζ) (chevalleySpec k C ζ)).comp
          (comulSpec hC hgood)) := by
    refine AlgHom.ext_of_adjoin_eq_top
      (deConciniKacSpecialization.adjoin_eq_top k C ζ) ?_
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩) <;>
      simp [add_comm, chevalleySpec_E, chevalleySpec_F, chevalleySpec_K]
  exact DFunLike.congr_fun h x

variable [CharZero k] {l : ℕ} (hC : C.IsFiniteType)
  (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
include hC hl hodd hd hζ hw

omit [CharZero k] in
theorem lCenterTensorHom_injective :
    Function.Injective (Algebra.TensorProduct.map (lCenterHom hC hl hodd hd hζ hw)
      (lCenterHom hC hl hodd hd hζ hw)) :=
  TensorProduct.map_injective_of_flat_flat (lCenterHom hC hl hodd hd hζ hw).toLinearMap
    (lCenterHom hC hl hodd hd hζ hw).toLinearMap (lCenterHom_injective hC hl hodd hd hζ hw)
    (lCenterHom_injective hC hl hodd hd hζ hw)

/-- The coproduct of a bracket in `Z₀`. -/
theorem comulSpec_lCenterHom_bracket
    {f g : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    {T T' : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ⊗[k]
      AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    (hf : comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
      (lCenterHom hC hl hodd hd hζ hw f) = Algebra.TensorProduct.map
        (lCenterHom hC hl hodd hd hζ hw) (lCenterHom hC hl hodd hd hζ hw) T)
    (hg : comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
      (lCenterHom hC hl hodd hd hζ hw g) = Algebra.TensorProduct.map
        (lCenterHom hC hl hodd hd hζ hw) (lCenterHom hC hl hodd hd hζ hw) T') :
    comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
        (lCenterHom hC hl hodd hd hζ hw ((lCenterBracket hC hl hodd hd hζ hw).bracket f g)) =
      Algebra.TensorProduct.map (lCenterHom hC hl hodd hd hζ hw) (lCenterHom hC hl hodd hd hζ hw)
        ((lCenterBracket hC hl hodd hd hζ hw).tensorBracket T T') := by
  have hcen := lCenterHom_mem_center hC hl hodd hd hζ hw
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset T
  obtain ⟨t, rfl⟩ := TensorProduct.exists_finset T'
  simp only [map_sum, Algebra.TensorProduct.map_tmul] at hf hg
  rw [lCenterHom_bracket, comulSpec_centreBracket hC _ (hcen f) (hcen g) s t _ _ _ _
    (fun i => hcen i.1) (fun i => hcen i.2) (fun j => hcen j.1) (fun j => hcen j.2) hf hg]
  simp only [map_sum, LinearMap.sum_apply, tensorBracket_tmul, map_add,
    Algebra.TensorProduct.map_tmul, map_mul, lCenterHom_bracket]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => add_comm _ _

omit [CharZero k] in
/-- The coordinate `y` of a simple root is a multiple of `F_i ^ l`, as `x` is of `E_i ^ l`. -/
theorem exists_F_pow_eq_smul {i : I} {p : Fin w.length}
    (hp : C.wordRoot w p = Finsupp.single i 1) [CharZero k] :
    ∃ c : k, c ≠ 0 ∧
      deConciniKacSpecialization.E k C ζ i ^ l =
        c • lCenterHom hC hl hodd hd hζ hw (rootCoordinate k w (.inl p)) ∧
      deConciniKacSpecialization.F k C ζ i ^ l =
        c • lCenterHom hC hl hodd hd hζ hw (rootCoordinate k w (.inr p)) := by
  obtain ⟨c, hc, h⟩ := exists_E_pow_eq_smul hC hl hodd hd hζ hw hp
  refine ⟨c, hc, h, ?_⟩
  have h2 := congrArg (chevalleySpec k C ζ) h
  rw [map_pow, chevalleySpec_E, map_smul, ← lCenterHom_coordinateSwap, rootCoordinate,
    coordinateSwap_single, neg_zero] at h2
  rw [rootCoordinate]
  exact h2

/-- The coproduct of the coordinates of a simple root, in `U_ζ ⊗ U_ζ`. -/
theorem comulSpec_lCenterHom_simple {i : I} {p : Fin w.length}
    (hp : C.wordRoot w p = Finsupp.single i 1) :
    comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
        (lCenterHom hC hl hodd hd hζ hw (rootCoordinate k w (.inl p))) =
      Algebra.TensorProduct.map (lCenterHom hC hl hodd hd hζ hw) (lCenterHom hC hl hodd hd hζ hw)
        (rootCoordinate k w (.inl p) ⊗ₜ single (0, Finsupp.single i 1, 0) 1 +
          1 ⊗ₜ rootCoordinate k w (.inl p)) ∧
    comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
        (lCenterHom hC hl hodd hd hζ hw (rootCoordinate k w (.inr p))) =
      Algebra.TensorProduct.map (lCenterHom hC hl hodd hd hζ hw) (lCenterHom hC hl hodd hd hζ hw)
        (rootCoordinate k w (.inr p) ⊗ₜ 1 +
          single (0, -Finsupp.single i 1, 0) 1 ⊗ₜ rootCoordinate k w (.inr p)) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  obtain ⟨c, hc, hE, hF⟩ := exists_F_pow_eq_smul hC hl hodd hd hζ hw hp
  have hE' : lCenterHom hC hl hodd hd hζ hw (rootCoordinate k w (.inl p)) =
      c⁻¹ • deConciniKacSpecialization.E k C ζ i ^ l := by
    rw [hE, inv_smul_smul₀ hc]
  have hF' : lCenterHom hC hl hodd hd hζ hw (rootCoordinate k w (.inr p)) =
      c⁻¹ • deConciniKacSpecialization.F k C ζ i ^ l := by
    rw [hF, inv_smul_smul₀ hc]
  have hK : ∀ μ : I →₀ ℤ, deConciniKacSpecialization.K k C ζ μ ^ l =
      lCenterHom hC hl hodd hd hζ hw (single (0, μ, 0) 1) := fun μ => by
    rw [lCenterHom_apply, coe_lCenterEquiv_torus, ← specHom_K hgood, ← map_pow, ← K_nsmul,
      specHom_K, natCast_zsmul]
  constructor
  · rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, hE',
      map_smul, comulSpec_E_pow hC hgood hl hodd hd hζ, smul_add, TensorProduct.smul_tmul',
      ← TensorProduct.tmul_smul, ← hK]
    rfl
  · rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, hF',
      map_smul, comulSpec_F_pow hC hgood hl hodd hd hζ, smul_add, TensorProduct.smul_tmul',
      ← TensorProduct.tmul_smul, ← hK]
    rfl

/-- **`Δ Z₀ ⊆ Z₀ ⊗ Z₀`.** -/
theorem comulSpec_lCenterHom_mem_range
    (f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
        (lCenterHom hC hl hodd hd hζ hw f) ∈
      (Algebra.TensorProduct.map (lCenterHom hC hl hodd hd hζ hw)
        (lCenterHom hC hl hodd hd hζ hw)).range := by
  set hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  let A := ((Algebra.TensorProduct.map (lCenterHom hC hl hodd hd hζ hw)
      (lCenterHom hC hl hodd hd hζ hw)).range).comap
    ((comulSpec hC hgood).comp (lCenterHom hC hl hodd hd hζ hw))
  suffices h : A = ⊤ from (h.ge Algebra.mem_top : f ∈ A)
  refine eq_top_of_bracket_closed hC hl hodd hd hζ hw A (fun f hf g hg => ?_)
    (fun i p hp => ?_) (fun i p hp => ?_) fun μ => ?_
  · obtain ⟨T, hT⟩ := hf
    obtain ⟨T', hT'⟩ := hg
    exact ⟨_, (comulSpec_lCenterHom_bracket hC hl hodd hd hζ hw hT.symm hT'.symm).symm⟩
  · exact ⟨_, (comulSpec_lCenterHom_simple hC hl hodd hd hζ hw hp).1.symm⟩
  · exact ⟨_, (comulSpec_lCenterHom_simple hC hl hodd hd hζ hw hp).2.symm⟩
  · refine ⟨single (0, μ, 0) 1 ⊗ₜ single (0, μ, 0) 1, ?_⟩
    show Algebra.TensorProduct.map _ _ _ =
      comulSpec hC hgood (lCenterHom hC hl hodd hd hζ hw (single (0, μ, 0) 1))
    rw [Algebra.TensorProduct.map_tmul, lCenterHom_apply, coe_lCenterEquiv_torus, comulSpec_K]

/-- **The comultiplication of `Z₀` in coordinates.** -/
def lCenterComul :
    AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) →ₐ[k]
      AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ⊗[k]
        AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
  (AlgEquiv.ofInjective _ (lCenterTensorHom_injective hC hl hodd hd hζ hw)).symm.toAlgHom.comp
    (((comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)).comp
      (lCenterHom hC hl hodd hd hζ hw)).codRestrict _
        (comulSpec_lCenterHom_mem_range hC hl hodd hd hζ hw))

/-- It is the restriction of the coproduct of `U_ζ`. -/
theorem map_lCenterComul
    (f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    Algebra.TensorProduct.map (lCenterHom hC hl hodd hd hζ hw) (lCenterHom hC hl hodd hd hζ hw)
        (lCenterComul hC hl hodd hd hζ hw f) =
      comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
        (lCenterHom hC hl hodd hd hζ hw f) := by
  exact congrArg Subtype.val
    ((AlgEquiv.ofInjective _ (lCenterTensorHom_injective hC hl hodd hd hζ hw)).apply_symm_apply
      ⟨_, comulSpec_lCenterHom_mem_range hC hl hodd hd hζ hw f⟩)

/-- A preimage of the coproduct is the comultiplication. -/
theorem lCenterComul_eq
    {f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    {T : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ⊗[k]
      AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    (h : comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
      (lCenterHom hC hl hodd hd hζ hw f) = Algebra.TensorProduct.map
        (lCenterHom hC hl hodd hd hζ hw) (lCenterHom hC hl hodd hd hζ hw) T) :
    lCenterComul hC hl hodd hd hζ hw f = T :=
  lCenterTensorHom_injective hC hl hodd hd hζ hw
    ((map_lCenterComul hC hl hodd hd hζ hw f).trans h)

/-- **The comultiplication respects the bracket.** -/
theorem lCenterComul_bracket
    (f g : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    lCenterComul hC hl hodd hd hζ hw ((lCenterBracket hC hl hodd hd hζ hw).bracket f g) =
      (lCenterBracket hC hl hodd hd hζ hw).tensorBracket (lCenterComul hC hl hodd hd hζ hw f)
        (lCenterComul hC hl hodd hd hζ hw g) :=
  lCenterComul_eq hC hl hodd hd hζ hw (comulSpec_lCenterHom_bracket hC hl hodd hd hζ hw
    (map_lCenterComul hC hl hodd hd hζ hw f).symm (map_lCenterComul hC hl hodd hd hζ hw g).symm)

/-- `Δ x = x ⊗ z + 1 ⊗ x` for the coordinate of a simple root. -/
theorem lCenterComul_simple_pos {i : I} {p : Fin w.length}
    (hp : C.wordRoot w p = Finsupp.single i 1) :
    lCenterComul hC hl hodd hd hζ hw (rootCoordinate k w (.inl p)) =
      rootCoordinate k w (.inl p) ⊗ₜ single (0, Finsupp.single i 1, 0) 1 +
        1 ⊗ₜ rootCoordinate k w (.inl p) :=
  lCenterComul_eq hC hl hodd hd hζ hw (comulSpec_lCenterHom_simple hC hl hodd hd hζ hw hp).1

/-- `Δ y = y ⊗ 1 + z⁻¹ ⊗ y` for the coordinate of a simple root. -/
theorem lCenterComul_simple_neg {i : I} {p : Fin w.length}
    (hp : C.wordRoot w p = Finsupp.single i 1) :
    lCenterComul hC hl hodd hd hζ hw (rootCoordinate k w (.inr p)) =
      rootCoordinate k w (.inr p) ⊗ₜ 1 +
        single (0, -Finsupp.single i 1, 0) 1 ⊗ₜ rootCoordinate k w (.inr p) :=
  lCenterComul_eq hC hl hodd hd hζ hw (comulSpec_lCenterHom_simple hC hl hodd hd hζ hw hp).2

/-- The torus monomials are group-like. -/
theorem lCenterComul_torus (μ : I →₀ ℤ) :
    lCenterComul hC hl hodd hd hζ hw (single (0, μ, 0) 1) =
      single (0, μ, 0) 1 ⊗ₜ single (0, μ, 0) 1 := by
  refine lCenterComul_eq hC hl hodd hd hζ hw ?_
  rw [Algebra.TensorProduct.map_tmul, lCenterHom_apply, coe_lCenterEquiv_torus, comulSpec_K]

/-- **The counit of `U_ζ` on `Z₀` is the evaluation at the identity.** -/
theorem counitSpec_lCenterHom
    (f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    counitSpec k C ζ (lCenterHom hC hl hodd hd hζ hw f) =
      aug k (Fin w.length) I (Fin w.length) f := by
  let A := AlgHom.equalizer ((counitSpec k C ζ).comp (lCenterHom hC hl hodd hd hζ hw))
    (aug k (Fin w.length) I (Fin w.length))
  suffices h : A = ⊤ from (h.ge Algebra.mem_top : f ∈ A)
  refine eq_top_of_bracket_closed hC hl hodd hd hζ hw A (fun f _ g _ => ?_)
    (fun i p hp => ?_) (fun i p hp => ?_) fun μ => ?_
  · show counitSpec k C ζ (lCenterHom hC hl hodd hd hζ hw _) = aug _ _ _ _ _
    rw [lCenterHom_bracket, counitSpec_centreBracket, aug_lCenterBracket]
  · obtain ⟨c, hc, hE, -⟩ := exists_F_pow_eq_smul hC hl hodd hd hζ hw hp
    show counitSpec k C ζ (lCenterHom hC hl hodd hd hζ hw _) = aug _ _ _ _ _
    rw [aug_rootCoordinate, ← inv_smul_smul₀ hc (lCenterHom hC hl hodd hd hζ hw _), ← hE,
      map_smul, map_pow, counitSpec_E, zero_pow (by omega), smul_zero]
  · obtain ⟨c, hc, -, hF⟩ := exists_F_pow_eq_smul hC hl hodd hd hζ hw hp
    show counitSpec k C ζ (lCenterHom hC hl hodd hd hζ hw _) = aug _ _ _ _ _
    rw [aug_rootCoordinate, ← inv_smul_smul₀ hc (lCenterHom hC hl hodd hd hζ hw _), ← hF,
      map_smul, map_pow, counitSpec_F, zero_pow (by omega), smul_zero]
  · show counitSpec k C ζ (lCenterHom hC hl hodd hd hζ hw _) = aug _ _ _ _ _
    rw [lCenterHom_apply, coe_lCenterEquiv_torus, counitSpec_K, aug_single, if_pos ⟨rfl, rfl⟩]

/-- **The evaluation at the identity is a right counit.** -/
theorem contractRight_aug_lCenterComul
    (f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    contractRight (aug k (Fin w.length) I (Fin w.length)).toLinearMap
      (lCenterComul hC hl hodd hd hζ hw f) = f := by
  set e := lCenterHom hC hl hodd hd hζ hw
  have key : ∀ T, e (contractRight (aug k (Fin w.length) I (Fin w.length)).toLinearMap T) =
      Algebra.TensorProduct.rid k k _ (Algebra.TensorProduct.map (AlgHom.id k _)
        (counitSpec k C ζ) (Algebra.TensorProduct.map e e T)) := fun T => by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [counitSpec_lCenterHom, e]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
  refine lCenterHom_injective hC hl hodd hd hζ hw ?_
  show e _ = e f
  rw [key, map_lCenterComul]
  have h := DFunLike.congr_fun (counitSpec_lTensor hC
    (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)) (e f)
  rw [AlgHom.comp_apply] at h
  rw [h]
  exact AlgEquiv.apply_symm_apply _ _

/-- **The evaluation at the identity is a left counit.** -/
theorem contractLeft_aug_lCenterComul
    (f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    contractLeft (aug k (Fin w.length) I (Fin w.length)).toLinearMap
      (lCenterComul hC hl hodd hd hζ hw f) = f := by
  set e := lCenterHom hC hl hodd hd hζ hw
  have key : ∀ T, e (contractLeft (aug k (Fin w.length) I (Fin w.length)).toLinearMap T) =
      Algebra.TensorProduct.lid k _ (Algebra.TensorProduct.map (counitSpec k C ζ)
        (AlgHom.id k _) (Algebra.TensorProduct.map e e T)) := fun T => by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [counitSpec_lCenterHom, e]
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
  refine lCenterHom_injective hC hl hodd hd hζ hw ?_
  show e _ = e f
  rw [key, map_lCenterComul]
  have h := DFunLike.congr_fun (counitSpec_rTensor hC
    (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)) (e f)
  rw [AlgHom.comp_apply] at h
  rw [h]
  exact AlgEquiv.apply_symm_apply _ _

/-- **Coassociativity.** -/
theorem lCenterComul_coassoc :
    (Algebra.TensorProduct.assoc k k k _ _ _).toAlgHom.comp
        ((Algebra.TensorProduct.map (lCenterComul hC hl hodd hd hζ hw) (.id k _)).comp
          (lCenterComul hC hl hodd hd hζ hw)) =
      (Algebra.TensorProduct.map (.id k _) (lCenterComul hC hl hodd hd hζ hw)).comp
        (lCenterComul hC hl hodd hd hζ hw) := by
  set e := lCenterHom hC hl hodd hd hζ hw
  set Δ := lCenterComul hC hl hodd hd hζ hw
  set Δ' := comulSpec hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)
  have hΔ : ∀ f, Algebra.TensorProduct.map e e (Δ f) = Δ' (e f) :=
    map_lCenterComul hC hl hodd hd hζ hw
  have hinj : Function.Injective
      (Algebra.TensorProduct.map e (Algebra.TensorProduct.map e e)) :=
    TensorProduct.map_injective_of_flat_flat e.toLinearMap
      (Algebra.TensorProduct.map e e).toLinearMap (lCenterHom_injective hC hl hodd hd hζ hw)
      (lCenterTensorHom_injective hC hl hodd hd hζ hw)
  have hleft : ∀ T, Algebra.TensorProduct.map e (Algebra.TensorProduct.map e e)
      (Algebra.TensorProduct.assoc k k k _ _ _ (Algebra.TensorProduct.map Δ (.id k _) T)) =
      Algebra.TensorProduct.assoc k k k _ _ _
        (Algebra.TensorProduct.map Δ' (.id k _) (Algebra.TensorProduct.map e e T)) := fun T => by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← hΔ]
      generalize Δ a = X
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul c d => simp
      | add c d hc hd => simp only [map_add, TensorProduct.add_tmul, hc, hd]
  have hright : ∀ T, Algebra.TensorProduct.map e (Algebra.TensorProduct.map e e)
      (Algebra.TensorProduct.map (.id k _) Δ T) =
      Algebra.TensorProduct.map (.id k _) Δ' (Algebra.TensorProduct.map e e T) := fun T => by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hΔ]
    | add a b ha hb => simp only [map_add, ha, hb]
  refine AlgHom.ext fun f => hinj ?_
  show Algebra.TensorProduct.map e _ (Algebra.TensorProduct.assoc k k k _ _ _
      (Algebra.TensorProduct.map Δ (.id k _) (Δ f))) =
    Algebra.TensorProduct.map e _ (Algebra.TensorProduct.map (.id k _) Δ (Δ f))
  rw [hleft, hright, hΔ]
  exact DFunLike.congr_fun (comulSpec_coassoc hC
    (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)) (e f)

/-- Coassociativity, for the linear maps. -/
theorem lCenterComul_assoc
    (f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    TensorProduct.assoc k _ _ _ ((lCenterComul hC hl hodd hd hζ hw).toLinearMap.rTensor _
        (lCenterComul hC hl hodd hd hζ hw f)) =
      (lCenterComul hC hl hodd hd hζ hw).toLinearMap.lTensor _
        (lCenterComul hC hl hodd hd hζ hw f) :=
  DFunLike.congr_fun (lCenterComul_coassoc hC hl hodd hd hζ hw) f

/-- The comultiplication and the Chevalley involution. -/
theorem lCenterComul_coordinateSwap
    (f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    lCenterComul hC hl hodd hd hζ hw (coordinateSwap k w f) =
      Algebra.TensorProduct.comm k _ _ (Algebra.TensorProduct.map (coordinateSwap k w).toAlgHom
        (coordinateSwap k w).toAlgHom (lCenterComul hC hl hodd hd hζ hw f)) := by
  refine lCenterComul_eq hC hl hodd hd hζ hw ?_
  rw [lCenterHom_coordinateSwap, comulSpec_chevalleySpec, ← map_lCenterComul]
  generalize lCenterComul hC hl hodd hd hζ hw f = T
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [lCenterHom_coordinateSwap]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The tensor bracket with the coproduct of a simple coordinate raises the degree of a shape. -/
theorem tensorBracket_mem_posShape {i : I} {p : Fin w.length}
    (hp : C.wordRoot w p = Finsupp.single i 1) {δ : I →₀ ℤ}
    {T : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ⊗[k]
      AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    (hT : T ∈ posShape k C w δ) :
    (lCenterBracket hC hl hodd hd hζ hw).tensorBracket
        (rootCoordinate k w (.inl p) ⊗ₜ single (0, Finsupp.single i 1, 0) 1 +
          1 ⊗ₜ rootCoordinate k w (.inl p)) T ∈
      posShape k C w (Finsupp.single i 1 + δ) := by
  set P := lCenterBracket hC hl hodd hd hζ hw
  induction hT using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem T hT =>
    obtain ⟨b, b', rfl, rfl⟩ := hT
    set wb := posWeight C w b with hwb
    have hwp : posWeight C w (Pi.single p 1) = Finsupp.single i 1 := by
      rw [posWeight_single, one_smul, hp]
    have hu : single ((0 : Fin w.length → ℕ), wb, b') (1 : k) =
        single ((0 : Fin w.length → ℕ), wb, (0 : Fin w.length → ℕ)) (1 : k) *
          posMonomial k w b' :=
      (single_torus_mul_posMonomial _ _).symm
    rw [map_add, LinearMap.add_apply, tensorBracket_tmul, tensorBracket_tmul]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
    · have hz : P.bracket (single (0, Finsupp.single i 1, 0) 1)
          (single ((0 : Fin w.length → ℕ), wb, b') (1 : k)) =
          (-torusEigenvalue k C ζ l (posWeight C w b') (Finsupp.single i 1)) •
            single ((0 : Fin w.length → ℕ), Finsupp.single i 1 + wb, b') (1 : k) := by
        rw [hu, P.leibniz, bracket_torus_torus hC hl hodd hd hζ hw, zero_mul, zero_add,
          P.bracket_skew_and_leibniz.1 (posMonomial k w b'),
          bracket_posMonomial_torus hC hl hodd hd hζ hw, mul_neg, mul_smul_comm, ← neg_smul]
        congr 1
        rw [mul_comm (posMonomial k w b'), single_torus_mul_posMonomial,
          AddMonoidAlgebra.single_mul_single, one_mul]
        simp [add_comm]
      rw [hz, TensorProduct.tmul_smul, ← posMonomial_single_one, ← posMonomial_add]
      refine Submodule.smul_mem _ _ ?_
      have h := mem_posShape (k := k) (C := C) (Pi.single p 1 + b) b'
      rw [map_add, hwp, add_assoc] at h
      exact h
    · rw [AddMonoidAlgebra.single_mul_single, one_mul]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
      rw [← add_assoc]
      exact tmul_torus_mem_posShape
        (bracket_mem_posDegree hC hl hodd hd hζ hw hp (posMonomial_mem_posDegree b)) b'
    · rw [one_mul, hu, P.leibniz, TensorProduct.tmul_add]
      refine add_mem ?_ ?_
      · rw [bracket_rootCoordinate_torus hC hl hodd hd hζ hw, smul_mul_assoc,
          TensorProduct.tmul_smul]
        refine Submodule.smul_mem _ _ ?_
        have h := posMonomial_tmul_mem_posShape (k := k) b
          (posMonomial_mem_posDegree (C := C) (Pi.single p 1 + b'))
        rw [map_add, hwp, posMonomial_add, posMonomial_single_one, add_left_comm, ← mul_assoc,
          mul_comm (single _ _) (rootCoordinate k w _)] at h
        exact h
      · rw [add_left_comm]
        exact posMonomial_tmul_mem_posShape b
          (bracket_mem_posDegree hC hl hodd hd hζ hw hp (posMonomial_mem_posDegree b'))
    · rw [bracket_one_left, TensorProduct.zero_tmul]
      exact zero_mem _

/-- **The shape of the coproduct of a positive monomial.** -/
theorem lCenterComul_posMonomial_mem (b : Fin w.length → ℕ) :
    lCenterComul hC hl hodd hd hζ hw (posMonomial k w b) ∈
      posShape k C w (posWeight C w b) := by
  refine posMonomial_mem_of_bracket_closed hC hl hodd hd hζ hw
    (fun δ => (posShape k C w δ).comap (lCenterComul hC hl hodd hd hζ hw).toLinearMap)
    ?_ (fun δ δ' f g hf hg => ?_) (fun i p hp => ?_) (fun i p δ f hp _ hf => ?_) b
  · rw [Submodule.mem_comap, AlgHom.toLinearMap_apply]
    have h := mem_posShape (k := k) (C := C) (w := w) 0 0
    rw [map_zero, add_zero, posMonomial_zero] at h
    rw [map_one, Algebra.TensorProduct.one_def]
    exact (AddMonoidAlgebra.one_def (R := k)
      (M := (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))).symm ▸ h
  · rw [Submodule.mem_comap, AlgHom.toLinearMap_apply] at hf hg ⊢
    rw [map_mul]
    exact mul_mem_posShape hf hg
  · rw [Submodule.mem_comap, AlgHom.toLinearMap_apply]
    rw [lCenterComul_simple_pos hC hl hodd hd hζ hw hp]
    have hwp : posWeight C w (Pi.single p 1) = Finsupp.single i 1 := by
      rw [posWeight_single, one_smul, hp]
    refine add_mem ?_ ?_
    · have h := mem_posShape (k := k) (C := C) (Pi.single p 1) 0
      rwa [hwp, map_zero, add_zero, posMonomial_single_one] at h
    · have h := mem_posShape (k := k) (C := C) (0 : Fin w.length → ℕ) (Pi.single p 1)
      rwa [map_zero, hwp, zero_add, posMonomial_zero] at h
  · rw [Submodule.mem_comap, AlgHom.toLinearMap_apply] at hf ⊢
    rw [lCenterComul_bracket, lCenterComul_simple_pos hC hl hodd hd hζ hw hp]
    exact tensorBracket_mem_posShape hC hl hodd hd hζ hw hp hf

/-- **The shape of the coproduct of a negative monomial.** -/
theorem lCenterComul_negMonomial_mem (a : Fin w.length → ℕ) :
    lCenterComul hC hl hodd hd hζ hw (single (a, 0, 0) 1) ∈
      Submodule.span k {T | ∃ a₁ a₂, posWeight C w a₁ + posWeight C w a₂ = posWeight C w a ∧
        T = single (a₁, -posWeight C w a₂, (0 : Fin w.length → ℕ)) (1 : k) ⊗ₜ[k]
          single (a₂, (0 : I →₀ ℤ), (0 : Fin w.length → ℕ)) (1 : k)} := by
  have h := lCenterComul_posMonomial_mem hC hl hodd hd hζ hw a
  have e : single (a, (0 : I →₀ ℤ), (0 : Fin w.length → ℕ)) (1 : k) =
      coordinateSwap k w (posMonomial k w a) := by
    rw [posMonomial, coordinateSwap_single, neg_zero]
  rw [e, lCenterComul_coordinateSwap]
  generalize lCenterComul hC hl hodd hd hζ hw (posMonomial k w a) = T at h ⊢
  induction h using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hx
  | mem T hT =>
    obtain ⟨b, b', hb, rfl⟩ := hT
    refine Submodule.subset_span ⟨b', b, by rw [add_comm, hb], ?_⟩
    simp [posMonomial, coordinateSwap_single]

end Uq

end QuantumGroup
