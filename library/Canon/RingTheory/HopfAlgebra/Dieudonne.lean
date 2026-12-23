import Canon.RingTheory.FormalGroup.Height
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.WittVector.Truncated

noncomputable section

universe u

open CategoryTheory Limits TensorProduct

namespace Coalgebra

variable (R : Type*) [CommSemiring R] (C : Type*) [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The iterated comultiplication `Δ^[n] : C → C^{⊗n}`: `Δ^[0] = ε` and
`Δ^[n+1] = (Δ^[n] ⊗ id) ∘ Δ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.2.
Catalogue: ht-def-verschiebung-map. -/
def iterComul : ∀ n : ℕ, C →ₗ[R] ⨂[R]^n C
  | 0 => (PiTensorProduct.isEmptyEquiv (R := R) (s := fun _ : Fin 0 => C) (Fin 0)).symm.toLinearMap
      ∘ₗ counit
  | n + 1 => (TensorPower.mulEquiv (R := R) (M := C) (n := n) (m := 1)).toLinearMap ∘ₗ
      _root_.TensorProduct.map (iterComul n)
        (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm.toLinearMap
      ∘ₗ comul

end Coalgebra

/-- The symmetrisation `∑_{σ ∈ Σ_n} σ` of the tensor power `M^{⊗n}`, permuting the factors.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.2.
Catalogue: ht-def-verschiebung-map. -/
def TensorPower.symmetrization (R : Type*) [CommSemiring R] (n : ℕ) (M : Type*)
    [AddCommMonoid M] [Module R M] : ⨂[R]^n M →ₗ[R] ⨂[R]^n M :=
  ∑ σ : Equiv.Perm (Fin n),
    ((PiTensorProduct.reindex R (fun _ : Fin n => M) σ).toLinearMap :
      ⨂[R]^n M →ₗ[R] ⨂[R]^n M)

namespace HopfAlgebra

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (H : Type u) [CommRing H]
  [HopfAlgebra κ H]

/-- The Frobenius twist `H^(p)` of a Hopf algebra `H` over a field `κ` of characteristic `p`: the
base change `κ ⊗_{φ,κ} H` of `H` along the Frobenius `φ : κ → κ`, the point of
`Algebra.frobeniusTwist`, as a Hopf algebra over `κ` through its first factor.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.2.
Catalogue: ht-def-frobenius-twist. -/
def FrobeniusTwist : Type u := (Algebra.frobeniusTwist κ p H).pt

/-- The commutative ring `H^(p)`, that of the pushout `σ*H`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.2.
Catalogue: ht-def-frobenius-twist. -/
instance : CommRing (FrobeniusTwist κ p H) :=
  inferInstanceAs (CommRing (Algebra.frobeniusTwist κ p H).pt)

/-- The Hopf algebra structure of `H^(p) = κ ⊗_{φ,κ} H`: Mathlib's base change of the Hopf
algebra `H` along the `κ`-algebra `φ : κ → κ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.2.
Catalogue: ht-def-frobenius-twist. -/
instance : HopfAlgebra κ (FrobeniusTwist κ p H) :=
  @TensorProduct.instHopfAlgebra κ κ H κ _ _ _ _ (frobenius κ p).toAlgebra _ _
    (frobenius κ p).toAlgebra (@IsScalarTower.right κ κ _ _ (frobenius κ p).toAlgebra)

/-- The canonical ring map `H → H^(p)`, `x ↦ x^(p) = 1 ⊗ x` (the coprojection `inr`); it
satisfies `λ^p x^(p) = (λx)^(p)`, and is a ring isomorphism when `κ` is perfect.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.2.
Catalogue: ht-def-frobenius-twist. -/
def FrobeniusTwist.twist : H →+* FrobeniusTwist κ p H := (Algebra.frobeniusTwist κ p H).inr.hom

/-- The Frobenius map `F : H^(p) → H`, `a ⊗ x ↦ a x^p` (so `x^(p) ↦ x^p`), as a map of
bialgebras (hence of Hopf algebras): the relative Frobenius of `H`, compatible with the
comultiplications since `Δ(x^p) = (Δx)^p` in characteristic `p`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.2.
Catalogue: ht-def-frobenius-map. -/
def frobeniusMap : FrobeniusTwist κ p H →ₐc[κ] H :=
  haveI : CharP H p := charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := κ) H) p
  haveI : CharP (H ⊗[κ] H) p :=
    charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := κ) (H ⊗[κ] H)) p
  let F : FrobeniusTwist κ p H →ₐ[κ] H :=
    { (Algebra.relativeFrobenius κ p H).hom with
      commutes' := fun c => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (PushoutCocone.IsColimit.inl_desc (Algebra.frobeniusTwistIsColimit κ p H)
          (CommRingCat.ofHom (algebraMap κ H)) (CommRingCat.ofHom (frobenius H p))
          (CommRingCat.hom_ext ((algebraMap κ H).frobenius_comm p)))) c }
  let tw : H →+* FrobeniusTwist κ p H := (Algebra.frobeniusTwist κ p H).inr.hom
  have ext : ∀ {T : Type u} [CommRing T] [Algebra κ T] {f g : FrobeniusTwist κ p H →ₐ[κ] T},
      (∀ x, f (tw x) = g (tw x)) → f = g :=
    fun {T} _ _ {f g} h => AlgHom.coe_ringHom_injective <| congrArg CommRingCat.Hom.hom <|
      PushoutCocone.IsColimit.hom_ext (Algebra.frobeniusTwistIsColimit κ p H)
        (k := CommRingCat.ofHom (f : FrobeniusTwist κ p H →+* T))
        (l := CommRingCat.ofHom (g : FrobeniusTwist κ p H →+* T))
        (CommRingCat.hom_ext <| RingHom.ext fun c => (f.commutes c).trans (g.commutes c).symm)
        (CommRingCat.hom_ext <| RingHom.ext h)
  have hF : ∀ x, F (tw x) = x ^ p := fun x =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (PushoutCocone.IsColimit.inr_desc (Algebra.frobeniusTwistIsColimit κ p H)
        (CommRingCat.ofHom (algebraMap κ H)) (CommRingCat.ofHom (frobenius H p))
        (CommRingCat.hom_ext ((algebraMap κ H).frobenius_comm p)))) x
  have hε : ∀ x, Coalgebra.counit (R := κ) (tw x) =
      Coalgebra.counit (R := κ) x ^ p := fun x =>
    (mul_one _).trans (frobenius_def (R := κ) (p := p) _)
  have hΔ : ∀ x, Coalgebra.comul (R := κ) (tw x) =
      ∑ i ∈ (Coalgebra.Repr.arbitrary κ x).index,
        tw ((Coalgebra.Repr.arbitrary κ x).left i) ⊗ₜ[κ]
          tw ((Coalgebra.Repr.arbitrary κ x).right i) := fun x => by
    let alg : Algebra κ κ := (frobenius κ p).toAlgebra
    change Coalgebra.comul (R := κ) (A := FrobeniusTwist κ p H)
      (@TensorProduct.tmul κ _ κ H _ _ alg.toModule _ 1 x : FrobeniusTwist κ p H) = _
    erw [@TensorProduct.comul_tmul κ κ κ H _ _ _ _ alg alg.toModule _ _
      (@IsScalarTower.right κ κ _ _ alg) _ _ 1 x]
    rw [CommSemiring.comul_apply, ← (Coalgebra.Repr.arbitrary κ x).eq]
    simp only [TensorProduct.tmul_sum, map_sum]
    rfl
  BialgHom.ofAlgHom F
    (ext fun x => by
      simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, hF, hε,
        Bialgebra.counit_pow])
    (ext fun x => by
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hF, hΔ, map_sum,
        Algebra.TensorProduct.map_tmul, Bialgebra.comul_pow, ← (Coalgebra.Repr.arbitrary κ x).eq,
        sum_pow_char, Algebra.TensorProduct.tmul_pow])

/-- A Verschiebung `V : H → H^(p)` of a Hopf algebra `H` over `κ` (the map dual to Frobenius): a
bialgebra map such that for every `x ∈ H` there is a presentation `V x = ∑ aᵢ yᵢ^(p)` with
`Δ^[p] x - ∑ aᵢ yᵢ^{⊗p}` in the image of the symmetrisation of `H^{⊗p}`. Since
`y^(p) ↦ y^{⊗p}` identifies `H^(p)` with `(H^{⊗p})^{Σ_p}` modulo that image, this determines
`V`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.2.
Catalogue: ht-def-verschiebung-map. -/
structure Verschiebung where
  /-- The Verschiebung as a map of bialgebras `H → H^(p)`. -/
  toBialgHom : H →ₐc[κ] FrobeniusTwist κ p H
  /-- `Δ^[p] x ≡ ∑ aᵢ yᵢ^{⊗p}` modulo symmetrisations, where
  `V x = ∑ aᵢ yᵢ^(p)`. -/
  exists_sub_mem_range : ∀ x : H, ∃ l : List (κ × H),
    toBialgHom x = (l.map fun q => q.1 • FrobeniusTwist.twist κ p H q.2).sum ∧
      Coalgebra.iterComul κ H p x -
          (l.map fun q => q.1 • PiTensorProduct.tprod κ fun _ : Fin p => q.2).sum
        ∈ LinearMap.range (TensorPower.symmetrization κ p H)

end HopfAlgebra

/-- The Witt vector `(f 0, …, f (m-1), 0, 0, …)` extending a finite coordinate vector by zeros.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.1.
Catalogue: ht-def-truncated-p-typical-witt-vectors. -/
def WittVector.extendByZero (p : ℕ) {T : Type u} [CommRing T] {m : ℕ} (f : Fin m → T) :
    WittVector p T :=
  WittVector.mk p fun i => if h : i < m then f ⟨i, h⟩ else 0

namespace TruncatedWittVector

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (κ : Type u) [CommRing κ]

/-- The polynomial ring `κ[X_0, …, X_{n-1}]` in the Witt coordinates, the representing ring of
`R ↦ W_n(R)` (a synonym carrying the Hopf structure below).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.1.
Catalogue: ht-def-truncated-p-typical-witt-vectors. -/
def CoordRing (p n : ℕ) (κ : Type u) [CommRing κ] : Type u := MvPolynomial (Fin n) κ

/-- The commutative ring `κ[X_0, …, X_{n-1}]`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.1.
Catalogue: ht-def-truncated-p-typical-witt-vectors. -/
instance : CommRing (CoordRing p n κ) := inferInstanceAs (CommRing (MvPolynomial (Fin n) κ))

/-- The `κ`-algebra `κ[X_0, …, X_{n-1}]`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.1.
Catalogue: ht-def-truncated-p-typical-witt-vectors. -/
instance : Algebra κ (CoordRing p n κ) := inferInstanceAs (Algebra κ (MvPolynomial (Fin n) κ))

/-- The comultiplication `X_k ↦ S_k(X ⊗ 1, 1 ⊗ X)`, `S_k` the `k`-th Witt addition polynomial.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.1.
Catalogue: ht-def-truncated-p-typical-witt-vectors. -/
def CoordRing.comul : CoordRing p n κ →ₐ[κ] CoordRing p n κ ⊗[κ] CoordRing p n κ :=
  MvPolynomial.aeval fun k =>
    (WittVector.extendByZero p
        (fun i => ((MvPolynomial.X i ⊗ₜ[κ] 1 : CoordRing p n κ ⊗[κ] CoordRing p n κ))) +
      WittVector.extendByZero p
        (fun i => ((1 ⊗ₜ[κ] MvPolynomial.X i : CoordRing p n κ ⊗[κ] CoordRing p n κ)))).coeff k

/-- The counit `X_k ↦ 0` (the zero Witt vector).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.1.
Catalogue: ht-def-truncated-p-typical-witt-vectors. -/
def CoordRing.counit : CoordRing p n κ →ₐ[κ] κ := MvPolynomial.aeval fun _ => 0

/-- The antipode `X_k ↦ N_k(X)`, `N_k` the `k`-th Witt negation polynomial.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.1.
Catalogue: ht-def-truncated-p-typical-witt-vectors. -/
def CoordRing.antipode : CoordRing p n κ →ₐ[κ] CoordRing p n κ :=
  MvPolynomial.aeval fun k =>
    (-WittVector.extendByZero p (fun i => (MvPolynomial.X i : CoordRing p n κ))).coeff k

/-- The Hopf algebra of `n`-truncated `p`-typical Witt vectors over `κ`: `Spec` of it is the ring
scheme `W_n`, its group law the Witt addition; coassociativity, counit and antipode laws are
transported from the ring laws of `WittVector p` (only coordinates `< n` are involved).
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.1.
Catalogue: ht-def-truncated-p-typical-witt-vectors. -/
instance : HopfAlgebra κ (CoordRing p n κ) := by
  have hpush : ∀ {T T' F : Type u} [CommRing T] [CommRing T'] [FunLike F T T']
      [RingHomClass F T T'] (φ : F) (f g : Fin n → T) (k : ℕ),
      φ ((WittVector.extendByZero p f + WittVector.extendByZero p g).coeff k) =
        (WittVector.extendByZero p (fun i => φ (f i)) +
          WittVector.extendByZero p (fun i => φ (g i))).coeff k := by
    intro T T' F _ _ _ _ φ f g k
    have hm : ∀ f : Fin n → T, WittVector.map (φ : T →+* T') (WittVector.extendByZero p f) =
        WittVector.extendByZero p (fun i => φ (f i)) := fun f => WittVector.ext fun i => by
      by_cases h : i < n <;>
        simp only [WittVector.extendByZero, WittVector.map_coeff, WittVector.coeff_mk, h,
          ↓reduceDIte, RingHom.coe_coe, map_zero]
    rw [← hm f, ← hm g, ← map_add, WittVector.map_coeff]; rfl
  have hpushL : ∀ {T B : Type u} [CommRing T] [Algebra κ T] [CommRing B] [Algebra κ B]
      (f g : Fin n → T) (k : ℕ),
      (WittVector.extendByZero p f + WittVector.extendByZero p g).coeff k ⊗ₜ[κ] (1 : B) =
        (WittVector.extendByZero p (fun i => f i ⊗ₜ[κ] (1 : B)) +
          WittVector.extendByZero p (fun i => g i ⊗ₜ[κ] (1 : B))).coeff k :=
    fun f g k => hpush (Algebra.TensorProduct.includeLeft (R := κ) (S := κ)) f g k
  have hpushR : ∀ {T B : Type u} [CommRing T] [Algebra κ T] [CommRing B] [Algebra κ B]
      (f g : Fin n → T) (k : ℕ),
      (1 : B) ⊗ₜ[κ] (WittVector.extendByZero p f + WittVector.extendByZero p g).coeff k =
        (WittVector.extendByZero p (fun i => (1 : B) ⊗ₜ[κ] f i) +
          WittVector.extendByZero p (fun i => (1 : B) ⊗ₜ[κ] g i)).coeff k :=
    fun f g k => hpush (Algebra.TensorProduct.includeRight (R := κ)) f g k
  have htr : ∀ {T : Type u} [CommRing T] (W y : WittVector p T) (k : Fin n),
      (WittVector.extendByZero p (fun i : Fin n => W.coeff i) + y).coeff k =
        (W + y).coeff k := by
    intro T _ W y k
    have ht : WittVector.truncate n (WittVector.extendByZero p fun i : Fin n => W.coeff i) =
        WittVector.truncate n W :=
      TruncatedWittVector.ext fun i => by
        simp only [WittVector.extendByZero, dite_eq_ite, WittVector.coeff_truncate,
          WittVector.coeff_mk, Fin.is_lt, ↓reduceIte]
    rw [← WittVector.coeff_truncate, ← WittVector.coeff_truncate (W + y), map_add, map_add, ht]
  have htr' : ∀ {T : Type u} [CommRing T] (W y : WittVector p T) (k : Fin n),
      (y + WittVector.extendByZero p (fun i : Fin n => W.coeff i)).coeff k = (y + W).coeff k :=
    fun W y k => by rw [add_comm y, add_comm y]; exact htr W y k
  have hE0 : ∀ {T : Type u} [CommRing T],
      WittVector.extendByZero p (fun _ : Fin n => (0 : T)) = 0 :=
    WittVector.ext fun i => by
      simp only [WittVector.extendByZero, dite_eq_ite, ite_self, WittVector.coeff_mk,
        WittVector.zero_coeff]
  have hEc : ∀ {T : Type u} [CommRing T] (f : Fin n → T) (k : Fin n),
      (WittVector.extendByZero p f).coeff k = f k := fun f k => by
    simp only [WittVector.extendByZero, WittVector.coeff_mk, Fin.is_lt, ↓reduceDIte, Fin.eta]
  let Xc : Fin n → CoordRing p n κ := MvPolynomial.X
  have hc : ∀ i, CoordRing.comul p n κ (Xc i) =
      (WittVector.extendByZero p (fun j => Xc j ⊗ₜ[κ] (1 : CoordRing p n κ)) +
        WittVector.extendByZero p (fun j => (1 : CoordRing p n κ) ⊗ₜ[κ] Xc j)).coeff i :=
    fun i => MvPolynomial.aeval_X _ i
  have hε : ∀ i, CoordRing.counit p n κ (Xc i) = 0 := fun i => MvPolynomial.aeval_X _ i
  have hS : ∀ i, CoordRing.antipode p n κ (Xc i) = (-WittVector.extendByZero p Xc).coeff i :=
    fun i => MvPolynomial.aeval_X _ i
  have ext : ∀ {B : Type u} [Semiring B] [Algebra κ B] {f g : CoordRing p n κ →ₐ[κ] B},
      (∀ i, f (Xc i) = g (Xc i)) → f = g := fun h => MvPolynomial.algHom_ext h
  letI : Bialgebra κ (CoordRing p n κ) := Bialgebra.ofAlgHom (CoordRing.comul p n κ)
    (CoordRing.counit p n κ)
    (ext fun k => by
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply, hc, hpush,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, hpushL, map_one,
        Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul, hpushR]
      rw [htr, htr', add_assoc])
    (ext fun k => by
      simp only [AlgHom.coe_comp, Function.comp_apply, hc, hpush, Algebra.TensorProduct.map_tmul,
        hε, AlgHom.coe_id, id_eq, zero_tmul, hE0, map_one, zero_add, hEc, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.lid_symm_apply])
    (ext fun k => by
      simp only [AlgHom.coe_comp, Function.comp_apply, hc, hpush, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq, map_one, hε, tmul_zero, hE0, add_zero, hEc, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.rid_symm_apply])
  have hc' : ∀ x, Bialgebra.comulAlgHom κ (CoordRing p n κ) x = CoordRing.comul p n κ x :=
    fun _ => rfl
  have hε' : ∀ x, Bialgebra.counitAlgHom κ (CoordRing p n κ) x = CoordRing.counit p n κ x :=
    fun _ => rfl
  exact HopfAlgebra.ofAlgHom (CoordRing.antipode p n κ)
    (show (Algebra.TensorProduct.lift (CoordRing.antipode p n κ) (AlgHom.id κ (CoordRing p n κ))
        fun _ _ => Commute.all _ _).comp (Bialgebra.comulAlgHom κ (CoordRing p n κ)) =
        (Algebra.ofId κ (CoordRing p n κ)).comp
          (Bialgebra.counitAlgHom κ (CoordRing p n κ)) from
      ext fun k => by
        simp only [AlgHom.coe_comp, Function.comp_apply, hc', hc, hpush,
          Algebra.TensorProduct.lift_tmul, hS, AlgHom.coe_id, id_eq, mul_one, map_one, one_mul,
          htr, neg_add_cancel, WittVector.zero_coeff, hε', hε, map_zero])
    (ext fun k => by
      simp only [AlgHom.coe_comp, Function.comp_apply, hc', hc, hpush,
        Algebra.TensorProduct.lift_tmul, AlgHom.coe_id, id_eq, map_one, mul_one, hS, one_mul,
        htr', add_neg_cancel, WittVector.zero_coeff, hε', hε, map_zero])

/-- The Hopf algebra `Wtκ_n = κ[a_1, a_p, …, a_{p^{n-1}}]` of `n`-truncated `p`-typical Witt
vectors over `κ`, `a_{p^i}` the Witt coordinate `X i`; `Wtκ_0 = κ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 1.3.1.
Catalogue: ht-def-truncated-p-typical-witt-vectors. -/
abbrev PTypicalHopf : Type u := CoordRing p n κ

end TruncatedWittVector
