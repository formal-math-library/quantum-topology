import Canon.Other.Proofs.HopfAlgebra.ModuleCategory
import Canon.Other.Proofs.Lemmas.QuantumGroup.LowestWeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorSpan
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace

/-!
# Maps out of a tensor product of two Weyl modules

Let `ξ` be the highest vector of `W(a)` and `η` a vector of the extreme weight `-b` of `W(m)`. At
every parameter `ξ ⊗ η` generates `W(a) ⊗ W(m)`, and a vector of weight `a - b` of a
finite-dimensional module of type 1 receives it once the `F_i^(r)`, `r > a_i`, kill that vector.

## Main statements

* `Canon.LusztigSpecialisation.exists_weylTensorHom`
* `Canon.LusztigSpecialisation.weylTensorHom_ext`
-/

noncomputable section

open Finsupp Module CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.FinDimModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] {g : H}
  (hg : IsPivotalElement k g) (X Y : FinDimModule k H)

/-- `x ⊗ (φ ⊗ y) ↦ φ (g x) y`, for a pivotal element `g`. -/
def pivotalContract : (X ⊗ (Xᘁ ⊗ Y) : FinDimModule k H) ⟶ Y :=
  (α_ X Xᘁ Y).inv ≫ (((pivotalMap hg X).hom ▷ Xᘁ) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ)) ▷ Y ≫ (λ_ Y).hom

/-- The linear map underlying `pivotalContract`. -/
def pivotalEval : X ⊗[k] (Module.Dual k X ⊗[k] Y) →ₗ[k] Y :=
  (pivotalContract hg X Y).hom.hom.hom

lemma pivotalEval_tmul (x : X) (φ : Module.Dual k X) (y : Y) :
    pivotalEval hg X Y (x ⊗ₜ[k] (φ ⊗ₜ[k] y)) = φ (X.action g x) • y := rfl

lemma pivotalEval_action (h : H) (t : X ⊗[k] (Module.Dual k X ⊗[k] Y)) :
    pivotalEval hg X Y ((X ⊗ (Xᘁ ⊗ Y) : FinDimModule k H).action h t) =
      Y.action h (pivotalEval hg X Y t) :=
  LinearMap.congr_fun ((pivotalContract hg X Y).comm h) t

lemma pivotalEval_eq_dualTensorHom (x : X) (t : Module.Dual k X ⊗[k] Y) :
    pivotalEval hg X Y (x ⊗ₜ[k] t) = dualTensorHom k X Y t (X.action g x) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul φ y => rw [pivotalEval_tmul, dualTensorHom_apply]
  | add a b ha hb =>
    rw [TensorProduct.tmul_add, map_add, map_add, LinearMap.add_apply, ha, hb]

/-- An element of `X* ⊗ Y` is determined by its contractions. -/
lemma eq_zero_of_pivotalEval {t : Module.Dual k X ⊗[k] Y}
    (h : ∀ x : X, pivotalEval hg X Y (x ⊗ₜ[k] t) = 0) : t = 0 := by
  refine (dualTensorHomEquiv k X Y).injective ((LinearMap.ext fun x => ?_).trans (map_zero _).symm)
  obtain ⟨x', rfl⟩ :=
    ((Module.End.isUnit_iff _).1 (hg.isGroupLikeElem.isUnit.map X.action)).2 x
  exact (pivotalEval_eq_dualTensorHom hg X Y x' t).symm.trans (h x')

end Canon.FinDimModule

namespace Canon.LusztigSpecialisation

open lusztigForm

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

section Negative

variable {n : I → ℕ} {M : Type u} [AddCommGroup M] [Module k M]
  [Module (LusztigSpecialisation D ζ) M] [IsScalarTower k (LusztigSpecialisation D ζ) M]
  {ν : I → ℤ} {v : M}

/-- A product of divided powers of the `F i` lowers a weight by its degree. -/
lemma fMonomial_smul_mem_weightSpace_sub (hv : v ∈ weightSpace D ζ M ν) (w : List (I × ℕ)) :
    ofForm D ζ (fMonomial D w) • v ∈
      weightSpace D ζ M (ν - D.weightLattice.rootHom (fDegree w)) := by
  induction w with
  | nil => simpa [fMonomial, fDegree] using hv
  | cons p w ih =>
    have h := dividedF_smul_mem_weightSpace_sub p.1 ih p.2
    rw [show fMonomial D (p :: w) = lusztigForm.dividedF D p.1 p.2 * fMonomial D w from rfl,
      map_mul, mul_smul]
    convert h using 2
    funext j
    simp [fDegree_cons, CartanDatum.weightLattice]
    ring

lemma globalMonomial_smul_mem_weightSpace (hv : v ∈ weightSpace D ζ M ν) (n : I → ℕ)
    (b : NegativeHalf.GlobalLabel D) :
    ofForm D ζ (globalMonomial b) • v ∈
      weightSpace D ζ M (ν - (fun i => (n i : ℤ)) + labelWeight n b) :=
  globalMonomial_induction b (fun g => ofForm D ζ g • v ∈
      weightSpace D ζ M (ν - (fun i => (n i : ℤ)) + labelWeight n b)) (by simp)
    (fun x y hx hy => by rw [map_add, add_smul]; exact add_mem hx hy)
    (fun c x hx => by rw [ofForm_smul, smul_assoc]; exact Submodule.smul_mem _ _ hx)
    fun w hw => by
      convert fMonomial_smul_mem_weightSpace_sub hv w using 2
      rw [← hw n]
      funext j
      simp [fWeight]

/-- A vector killed by the `F_i^(r)`, `r > n_i`, is the value at the highest vector of a linear
map out of `W(n)` that commutes with the negative part. -/
lemma exists_negativePart_linearMap
    (hF : ∀ i r, n i < r → ofForm D ζ (dividedF D i r) • v = 0) :
    ∃ L : WeylModule D ζ n →ₗ[k] M, ∀ g ∈ negativePart D,
      L (ofForm D ζ g • weylVector D ζ n) = ofForm D ζ g • v := by
  refine ⟨(weylGlobalBasis D ζ n).constr k fun b => ofForm D ζ (globalMonomial b.1) • v,
    fun g hg => ?_⟩
  have h := mem_span_globalMonomial hg
  clear hg
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    by_cases hb : b ∈ weylLabels D n
    · rw [show ofForm D ζ (globalMonomial b) • weylVector D ζ n =
        weylGlobalBasis D ζ n ⟨b, hb⟩ by rw [weylGlobalBasis_apply]; rfl, Basis.constr_basis]
    · rw [globalMonomial_smul_eq_zero hF hb, globalMonomial_smul_eq_zero
        (fun i r hr => dividedF_smul_weylVector i hr) hb, map_zero]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, add_smul, ha, hb]
  | smul c a _ ha => simp only [ofForm_smul, smul_assoc, map_smul, ha]

end Negative

section Hom

variable [Fintype I] (hD : D.IsFiniteType) {a b m : I → ℕ}
  {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ D.weightLattice.weylGroup)
  (hwm : w (-fun i => (b i : ℤ)) = fun i => (m i : ℤ))
  {η : WeylModule D ζ m}
  (hηspan : weightSpace D ζ (WeylModule D ζ m) (-fun i => (b i : ℤ)) = k ∙ η)
include hD hw hwm hηspan

variable [FiniteDimensional k (WeylModule D ζ a)] [FiniteDimensional k (WeylModule D ζ m)]

/-- A vector of weight `a - b` killed by the `F_i^(r)`, `r > a_i`, receives `ξ ⊗ η`. -/
theorem exists_weylTensorHom (E : FinDimModule k (LusztigSpecialisation D ζ)) {v : E}
    (hv : v ∈ weightSpace D ζ E ((fun i => (a i : ℤ)) - fun i => (b i : ℤ)))
    (hvF : ∀ i r, a i < r → ofForm D ζ (dividedF D i r) • v = 0) :
    ∃ g : (FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ a) ⊗
          FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ m) :
          FinDimModule k (LusztigSpecialisation D ζ)) →ₗ[LusztigSpecialisation D ζ] E,
      g (weylVector D ζ a ⊗ₜ[k] η) = v := by
  classical
  have hpiv := isPivotalElement_pivotalElement (ζ := ζ) hD
  let X := FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ a)
  let Z := FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ m)
  let Y : FinDimModule k (LusztigSpecialisation D ζ) := Xᘁ ⊗ E
  let ev : X ⊗[k] Y →ₗ[k] E := FinDimModule.pivotalEval hpiv X E
  obtain ⟨L, hL⟩ := exists_negativePart_linearMap hvF
  set u₀ : LusztigSpecialisation D ζ := ofForm D ζ (K D (-D.twoRho))
  have hu₀ : u₀ * pivotalElement D ζ = 1 := by
    show ofForm D ζ (K D (-D.twoRho)) * ofForm D ζ (K D D.twoRho) = 1
    rw [← map_mul, lusztigForm.K_mul_K, neg_add_cancel,
      show K D 0 = 1 from Subtype.ext (by simp [K]), map_one]
  have := Module.Finite.finite_basis (weylGlobalBasis D ζ a)
  cases nonempty_fintype (weylLabels D a)
  let φ : weylLabels D a → Module.Dual k X := fun c =>
    (weylGlobalBasis D ζ a).coord c ∘ₗ X.action u₀
  let Φ : Y := ∑ c, (φ c) ⊗ₜ[k] (ofForm D ζ (globalMonomial c.1) • v : E)
  -- the contraction of `Φ` is the linear map of the negative part
  have hev : ∀ x : X, ev (x ⊗ₜ[k] Φ) = L x := fun x => by
    have hx : ∀ c, φ c (X.action (pivotalElement D ζ) x) = (weylGlobalBasis D ζ a).repr x c := by
      intro c
      show (weylGlobalBasis D ζ a).coord c (X.action u₀ (X.action (pivotalElement D ζ) x)) = _
      rw [← Module.End.mul_apply, ← map_mul, hu₀, map_one]
      rfl
    let x' : WeylModule D ζ a := x
    show FinDimModule.pivotalEval hpiv X E (x ⊗ₜ[k] (∑ c, φ c ⊗ₜ[k]
      (ofForm D ζ (globalMonomial c.1) • v : E) : Module.Dual k X ⊗[k] E)) = L x'
    rw [TensorProduct.tmul_sum, map_sum]
    refine Eq.trans ?_ (congrArg L ((weylGlobalBasis D ζ a).sum_repr x'))
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine (FinDimModule.pivotalEval_tmul hpiv X E x (φ c) _).trans ?_
    rw [hx c, map_smul, weylGlobalBasis_apply]
    exact congrArg _ (hL _ (globalMonomial_mem c.1)).symm
  have hev_smul : ∀ (h : LusztigSpecialisation D ζ) (t : X ⊗[k] Y),
      ev ((X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ)).action h t) = E.action h (ev t) :=
    fun h t => FinDimModule.pivotalEval_action hpiv X E h t
  -- its weight
  have hΦ : Φ ∈ weightSpace D ζ Y (-fun i => (b i : ℤ)) := by
    refine Submodule.sum_mem _ fun c _ => ?_
    have hφc : (show (Xᘁ : FinDimModule k _) from φ c) ∈
        weightSpace D ζ (Xᘁ : FinDimModule k _) (-labelWeight a c.1) := by
      refine mem_weightSpace_rightDual (X := X) (isTypeOne_weylModule D ζ a) fun ρ hρ x hx => ?_
      let x' : WeylModule D ζ a := x
      have hxρ : x' ∈ weightSpace D ζ (WeylModule D ζ a) ρ := hx
      have hx' : u₀ • x' ∈ weightSpace D ζ (WeylModule D ζ a) ρ := by
        rw [ofForm_K_smul_of_mem hxρ]
        exact Submodule.smul_mem _ _ hxρ
      by_contra hne
      refine hρ ?_
      have hx'' := mem_span_of_mem_of_iSupIndep iSupIndep_weightSpace
        (f := weylGlobalBasis D ζ a) (wt := fun c => labelWeight a c.1) (s := Set.univ)
        (fun c _ => by rw [weylGlobalBasis_apply]; exact weylGlobalVector_mem_weightSpace ζ c.1) hx'
        (by rw [Set.image_univ, (weylGlobalBasis D ζ a).span_eq]; trivial)
      by_contra hc
      refine hne ?_
      show (weylGlobalBasis D ζ a).coord c (u₀ • x') = 0
      generalize u₀ • x' = z at hx''
      induction hx'' using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨d, ⟨-, hd⟩, rfl⟩ := hy
        rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne]
        rintro rfl
        exact hc hd.symm
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | smul r y _ hy => rw [map_smul, hy, smul_zero]
    convert tmul_mem_weightSpace hφc (globalMonomial_smul_mem_weightSpace hv a c.1) using 2
    abel
  -- it is a lowest vector
  have hΦF : ∀ i r, r ≠ 0 → ofForm D ζ (dividedF D i r) • Φ = 0 := by
    intro i r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro hr
    refine FinDimModule.eq_zero_of_pivotalEval hpiv X E fun x => ?_
    show ev (x ⊗ₜ[k] (ofForm D ζ (dividedF D i r) • Φ)) = 0
    set x₀ : X := ofForm D ζ (K D (Finsupp.single i (r : ℤ))) • x
    have hx₀ : ofForm D ζ (K D (Finsupp.single i (-(r : ℤ)))) • x₀ = x := by
      rw [← mul_smul, ← map_mul, lusztigForm.K_mul_K, ← Finsupp.single_add, neg_add_cancel,
        Finsupp.single_zero, show K D 0 = 1 from Subtype.ext (by simp [K]), map_one, one_smul]
    have key := hev_smul (ofForm D ζ (dividedF D i r)) (x₀ ⊗ₜ[k] Φ)
    rw [smul_tmul_of_comul_eq_sum (comul_ofForm_of_eq_sum (lusztigForm.comul_dividedF i r)) X Y
      x₀ Φ, map_sum] at key
    have hlin : E.action (ofForm D ζ (dividedF D i r)) (ev (x₀ ⊗ₜ[k] Φ)) =
        ev ((ofForm D ζ (dividedF D i r) • x₀) ⊗ₜ[k] Φ) := by
      rw [hev, hev]
      have hspan : (x₀ : WeylModule D ζ a) ∈ Submodule.span k
          (Set.range fun l => ofForm D ζ (fMonomial D l) • weylVector D ζ a) := by
        rw [span_fMonomial_smul_weylVector]; trivial
      have key' : ∀ z ∈ Submodule.span k
          (Set.range fun l => ofForm D ζ (fMonomial D l) • weylVector D ζ a),
          ofForm D ζ (dividedF D i r) • L z = L (ofForm D ζ (dividedF D i r) • z) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨l, rfl⟩ := hz
          have hl : fMonomial D l ∈ negativePart D := Submodule.subset_span ⟨l, rfl⟩
          have hl' : dividedF D i r * fMonomial D l ∈ negativePart D :=
            Submodule.subset_span ⟨(i, r) :: l, by simp [fMonomial]⟩
          rw [hL _ hl, ← mul_smul, ← mul_smul, ← map_mul, hL _ hl']
        | zero => simp
        | add y z _ _ hy hz => simp only [map_add, smul_add, hy, hz]
        | smul c y _ hy =>
          simp only [map_smul, smul_comm (ofForm D ζ (dividedF D i r)) c, hy]
      exact key' _ hspan
    rw [hlin] at key
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    rw [Finset.sum_range_succ, Finset.sum_range_succ'] at key
    simp only [Nat.sub_self, Nat.cast_zero, neg_zero, Finsupp.single_zero, sub_self, mul_zero,
      LaurentPolynomial.T_zero, one_smul, dividedF_zero, mul_one, map_one, zero_mul, Nat.sub_zero,
      one_mul, show K D 0 = 1 from Subtype.ext (by simp [K]), Module.End.one_apply,
      ← FinDimModule.smul_def, Nat.succ_eq_add_one] at key
    rw [Finset.sum_eq_zero (fun j hj => ?_), zero_add, add_eq_right, hx₀] at key
    · exact key
    · rw [ih _ (by simp at hj; omega) (by simp at hj; omega),
        TensorProduct.tmul_zero, map_zero]
  obtain ⟨f, hf⟩ := exists_weylModuleHom_of_lowest hD hw hwm hηspan hΦ hΦF
  let F : Z ⟶ Y := (FinDimModule.homEquiv Z Y).symm f
  refine ⟨FinDimModule.homEquiv _ _ ((X ◁ F) ≫ FinDimModule.pivotalContract hpiv X E), ?_⟩
  show ev ((weylVector D ζ a : X) ⊗ₜ[k] f η) = v
  rw [hf]
  refine (hev _).trans ?_
  show L (weylVector D ζ a) = v
  simpa [fMonomial] using hL 1 (Submodule.subset_span ⟨[], by simp [fMonomial]⟩)

omit [FiniteDimensional k (WeylModule D ζ a)] [Fintype I] in
/-- The weight space of `-b` generates the Weyl module. -/
lemma span_lowest_eq_top (hη : η ≠ 0) :
    Submodule.span (LusztigSpecialisation D ζ) {η} = ⊤ := by
  set S := Submodule.span (LusztigSpecialisation D ζ) {η}
  have : FiniteDimensional k S :=
    Module.Finite.of_injective (S.subtype.restrictScalars k) Subtype.val_injective
  have hbot : weightSpace D ζ S (-fun i => (b i : ℤ)) ≠ ⊥ := (Submodule.ne_bot_iff _).2
    ⟨⟨η, Submodule.mem_span_singleton_self η⟩, (mem_weightSpace_submodule S).2
      (hηspan ▸ Submodule.mem_span_singleton_self η), fun e => hη (congrArg Subtype.val e)⟩
  obtain ⟨h, hh, hh0⟩ := (Submodule.ne_bot_iff _).1 (weightSpace_weylGroup_ne_bot hw hbot)
  rw [hwm] at hh
  have hh' := (mem_weightSpace_submodule S).1 hh
  rw [weightSpace_weylModule_top ζ hD] at hh'
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hh'
  have hc0 : c ≠ 0 := fun h0 => hh0 (Subtype.ext (by rw [← hc, h0, zero_smul]; rfl))
  have hvS : weylVector D ζ m ∈ S := by
    rw [← inv_smul_smul₀ hc0 (weylVector D ζ m), hc]
    exact Submodule.smul_of_tower_mem _ _ h.2
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨u, rfl⟩ := WeylModule.mk_surjective x
  rw [WeylModule.mk_eq_smul]
  exact S.smul_mem u hvS

omit [Fintype I] in
/-- Maps out of `W(a) ⊗ W(m)` agree when they agree on `ξ ⊗ η`. -/
theorem weylTensorHom_ext (hη : η ≠ 0)
    (hηF : ∀ i r, r ≠ 0 → ofForm D ζ (dividedF D i r) • η = 0) {V : Type u} [AddCommGroup V]
    [Module k V] [Module (LusztigSpecialisation D ζ) V]
    [IsScalarTower k (LusztigSpecialisation D ζ) V]
    {f g : (FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ a) ⊗
        FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ m) :
        FinDimModule k (LusztigSpecialisation D ζ)) →ₗ[LusztigSpecialisation D ζ] V}
    (h : f (weylVector D ζ a ⊗ₜ[k] η) = g (weylVector D ζ a ⊗ₜ[k] η)) : f = g := by
  let X := FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ a)
  let Z := FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ m)
  set S := LinearMap.eqLocus f g
  have hx : ∀ x : X, (x ⊗ₜ[k] (η : Z) : X ⊗[k] Z) ∈ S := by
    let ι : WeylModule D ζ a →ₗ[k] X := LinearMap.id
    let Θ : WeylModule D ζ a →ₗ[k] X ⊗[k] Z := (TensorProduct.mk k X Z).flip (η : Z) ∘ₗ ι
    suffices key : ∀ x ∈ Submodule.span k
        (Set.range fun w => ofForm D ζ (fMonomial D w) • weylVector D ζ a), Θ x ∈ S from
      fun x => key x (span_fMonomial_smul_weylVector.ge Submodule.mem_top)
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      induction l with
      | nil => simp only [fMonomial, List.map_nil, List.prod_nil, map_one, one_smul]; exact h
      | cons q l ih =>
        have e : (X ⊗ Z : FinDimModule k (LusztigSpecialisation D ζ)).action
            (ofForm D ζ (dividedF D q.1 q.2))
            (Θ (ofForm D ζ (fMonomial D l) • weylVector D ζ a)) =
            Θ (ofForm D ζ (fMonomial D (q :: l)) • weylVector D ζ a) := by
          refine (smul_tmul_of_comul_eq_sum (comul_ofForm_of_eq_sum
            (lusztigForm.comul_dividedF q.1 q.2)) X Z
            (ofForm D ζ (fMonomial D l) • weylVector D ζ a : X) (η : Z)).trans ?_
          rw [Finset.sum_eq_single q.2]
          · simp [fMonomial, mul_smul, show K D 0 = 1 from Subtype.ext (by simp [K]), Θ]
            rfl
          · intro j hj hne
            have : Z.action (ofForm D ζ (dividedF D q.1 (q.2 - j))) (η : Z) = 0 :=
              hηF q.1 _ (by simp at hj; omega)
            rw [this, TensorProduct.tmul_zero]
          · simp
        exact e ▸ S.smul_mem _ ih
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy =>
      rw [map_smul]
      exact Submodule.smul_of_tower_mem
        (M := (X ⊗ Z : FinDimModule k (LusztigSpecialisation D ζ))) S c hy
  refine LinearMap.ext fun t => ?_
  suffices key : ∀ t : X ⊗[k] Z, t ∈ S from key t
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add y z hy hz => exact add_mem hy hz
  | tmul x y =>
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
      ((span_lowest_eq_top hD hw hwm hηspan hη).ge (Submodule.mem_top
        (x := (y : WeylModule D ζ m))))
    exact FinDimModule.mem_of_right X Z S
      (isPivotalElement_pivotalElement hD).antipode_bijective hx u x

end Hom

end Canon.LusztigSpecialisation
