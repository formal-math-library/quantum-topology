import Canon.RingTheory.WeylAlgebra.OrderFiltration
import Canon.AlgebraicGeometry.DModule.Transfer
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section

open CategoryTheory Opposite MvPolynomial AlgebraicGeometry

universe u

namespace Algebra

variable (k : Type*) [CommRing k]

section Helpers

variable {A : Type*} [CommRing A] [Algebra k A]

private lemma mulLeft_mem_diffOpOfOrderLE_zero (b : A) :
    LinearMap.mulLeft k b ∈ diffOpOfOrderLE k A 0 :=
  Submodule.mem_iInf _ |>.2 fun c => LinearMap.mem_ker.2 <| LinearMap.ext fun a => by
    simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, Module.End.mul_apply, LinearMap.zero_apply]
    ring

private lemma pderiv_mem_diffOpOfOrderLE_one {σ : Type*} (i : σ) :
    (pderiv i : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)).toLinearMap ∈
      diffOpOfOrderLE k (MvPolynomial σ k) 1 := by
  refine Submodule.mem_iInf _ |>.2 fun b => ?_
  rw [Submodule.mem_comap]
  convert mulLeft_mem_diffOpOfOrderLE_zero k (pderiv i b) using 1
  refine LinearMap.ext fun a => ?_
  simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, Module.End.mul_apply, Derivation.coeFn_coe, Derivation.leibniz,
    smul_eq_mul]
  ring

private lemma pderiv_not_mem_diffOpOfOrderLE_zero [Nontrivial k] {σ : Type*} (i : σ) :
    (pderiv i : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)).toLinearMap ∉
      diffOpOfOrderLE k (MvPolynomial σ k) 0 := fun h => by
  have := LinearMap.congr_fun (LinearMap.mem_ker.1 (Submodule.mem_iInf _ |>.1 h (X i))) 1
  simp [mulCommutator, Derivation.coeFn_coe] at this

end Helpers

/-- `∂/∂X_i` is a differential operator on `k[X_i]`: it lies in `D(n)`. -/
theorem pderiv_mem_differentialOperators {σ : Type*} (i : σ) :
    (pderiv i : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)).toLinearMap ∈
      differentialOperators k (MvPolynomial σ k) :=
  ⟨1, pderiv_mem_diffOpOfOrderLE_one k i⟩

/-- `D(1)` is not commutative: its elements `X` and `∂` satisfy `∂X − X∂ = 1` and `X∂ ≠ ∂X`. -/
theorem differentialOperators_exists_commutator_eq_one [Nontrivial k] :
    ∃ x d : differentialOperators k (MvPolynomial (Fin 1) k),
      d * x - x * d = 1 ∧ x * d ≠ d * x := by
  refine ⟨⟨_, 0, mulLeft_mem_diffOpOfOrderLE_zero k (X 0)⟩,
    ⟨_, pderiv_mem_differentialOperators k 0⟩, ?_⟩
  have h : ((pderiv 0 : Derivation k (MvPolynomial (Fin 1) k) _).toLinearMap *
      LinearMap.mulLeft k (X 0) - LinearMap.mulLeft k (X 0) * (pderiv 0).toLinearMap :
        Module.End k (MvPolynomial (Fin 1) k)) = 1 := LinearMap.ext fun a => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, Derivation.leibniz, pderiv_X_self, smul_eq_mul, Module.End.one_apply]
    ring
  refine ⟨Subtype.ext h, fun e => ?_⟩
  have e' := congrArg Subtype.val e
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul] at e'
  rw [← e', sub_self] at h
  exact one_ne_zero (LinearMap.congr_fun h 1).symm

/-- Evaluation at `0`, `f ↦ f(0)`, is `k`-linear of infinite order (`ad_X^m` of it sends `1` to
`±X^m`), so it is not in `D(1)`: `Diff_k(A) ≠ End_k(A)`. -/
theorem evalZero_not_mem_differentialOperators [Nontrivial k] :
    (Algebra.ofId k (MvPolynomial (Fin 1) k)).toLinearMap ∘ₗ
        (aeval (0 : Fin 1 → k)).toLinearMap ∉ differentialOperators k (MvPolynomial (Fin 1) k) := by
  set T : Module.End k (MvPolynomial (Fin 1) k) :=
    (Algebra.ofId k (MvPolynomial (Fin 1) k)).toLinearMap ∘ₗ (aeval (0 : Fin 1 → k)).toLinearMap
    with hTdef
  have hcomm (m : ℕ) : mulCommutator k _ (X 0) (LinearMap.mulLeft k (X 0 ^ m) * T) =
      -(LinearMap.mulLeft k (X 0 ^ (m + 1)) * T) := LinearMap.ext fun f => by
    simp [mulCommutator, hTdef, pow_succ]
    ring
  have key (n : ℕ) : ∀ m, LinearMap.mulLeft k (X 0 ^ m) * T ∉
      diffOpOfOrderLE k (MvPolynomial (Fin 1) k) n := by
    induction n with
    | zero =>
      intro m h
      have h1 := LinearMap.mem_ker.1 (Submodule.mem_iInf _ |>.1 h (X 0))
      rw [hcomm, neg_eq_zero] at h1
      have := LinearMap.congr_fun h1 1
      simp [hTdef, X_pow_eq_monomial] at this
    | succ n ih =>
      intro m h
      have h1 := Submodule.mem_iInf _ |>.1 h (X 0)
      rw [Submodule.mem_comap, hcomm] at h1
      exact ih (m + 1) (neg_mem_iff.1 h1)
  have hT : LinearMap.mulLeft k (X 0 ^ 0) * T = T := LinearMap.ext fun f => by simp
  rintro ⟨n, hn⟩
  exact key n 0 (by rw [hT]; exact hn)

/-- Degenerate case `n = 0` (`A = k`): every `k`-linear endomorphism of `k` is multiplication by
a scalar, so `Diff_k(k) = End_k(k)`. -/
theorem differentialOperators_self_eq_top : differentialOperators k k = ⊤ :=
  eq_top_iff.2 fun T => ⟨0, Submodule.mem_iInf _ |>.2 fun b => LinearMap.mem_ker.2 <|
    LinearMap.ext fun x => by
      simp only [mulCommutator, LinearMap.sub_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, Module.End.mul_apply, LinearMap.zero_apply]
      rw [← smul_eq_mul b x, map_smul, smul_eq_mul, sub_self]⟩

private lemma mem_diffOpOrderLT_succ_iff {A : Type*} [CommRing A] [Algebra k A] (n : ℕ)
    (T : Module.End k A) : T ∈ diffOpOrderLT (AlgHom.id k A) (n + 1) ↔
      T ∈ diffOpOfOrderLE k A n := by
  have hc (T : Module.End k A) (b : A) :
      diffOpCommutator (AlgHom.id k A) T b = mulCommutator k A b T := rfl
  induction n generalizing T with
  | zero =>
    simp only [mem_diffOpOrderLT_succ, diffOpOrderLT_zero, Submodule.mem_bot, diffOpOfOrderLE,
      Submodule.mem_iInf, LinearMap.mem_ker]
    exact forall_congr' fun b => by rw [hc]
  | succ n ih =>
    simp only [mem_diffOpOrderLT_succ (n := n + 1), diffOpOfOrderLE, Submodule.mem_iInf,
      Submodule.mem_comap]
    exact forall_congr' fun b => by rw [hc]; exact ih _

/-- `Diff_k(A)` (order `≤ n`, Miličić) is the ring `D_X = Algebra.diffOp k A` of
`Canon.AlgebraicGeometry.DModule.Transfer` (order `< n + 1`, the same commutator). -/
theorem differentialOperators_eq_diffOp (A : Type*) [CommRing A] [Algebra k A] :
    differentialOperators k A = diffOp k A := by
  have hmono : Monotone (diffOpOrderLT (AlgHom.id k A)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero => exact bot_le
    | succ n ih => exact fun T hT b => ih (hT b)
  ext T
  change (∃ n, T ∈ diffOpOfOrderLE k A n) ↔ T ∈ ⨆ n, diffOpOrderLT (AlgHom.id k A) n
  rw [Submodule.mem_iSup_of_directed _ hmono.directed_le]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, (mem_diffOpOrderLT_succ_iff k n T).2 hn⟩
  · rintro ⟨_ | n, hn⟩
    · exact ⟨0, by rw [(Submodule.mem_bot _).1 hn]; exact zero_mem _⟩
    · exact ⟨n, (mem_diffOpOrderLT_succ_iff k n T).1 hn⟩

/-- The order filtration vanishes in negative degrees: `F_p Diff_k(A) = 0` for `p < 0`. -/
theorem orderFiltration_of_neg (A : Type*) [CommRing A] [Algebra k A] (p : ℤ) (hp : p < 0) :
    orderFiltration k A p = ⊥ := by
  cases p with
  | ofNat n => exact absurd hp (not_lt.2 (Int.natCast_nonneg n))
  | negSucc n => rfl

/-- `∂/∂X_i` has order exactly one: it lies in `F_1` but not in `F_0`. -/
theorem pderiv_mem_orderFiltration_one [Nontrivial k] {σ : Type*} (i : σ) :
    (⟨_, pderiv_mem_differentialOperators k i⟩ : differentialOperators k (MvPolynomial σ k)) ∈
        orderFiltration k _ 1 ∧
      (⟨_, pderiv_mem_differentialOperators k i⟩ : differentialOperators k (MvPolynomial σ k)) ∉
        orderFiltration k _ 0 :=
  ⟨pderiv_mem_diffOpOfOrderLE_one k i, pderiv_not_mem_diffOpOfOrderLE_zero k i⟩

/-- Multiplication by `b ∈ A` is a differential operator of order `0`. -/
theorem mulLeft_mem_orderFiltration_zero {A : Type*} [CommRing A] [Algebra k A] (b : A) :
    (⟨_, 0, mulLeft_mem_diffOpOfOrderLE_zero k b⟩ : differentialOperators k A) ∈
      orderFiltration k A 0 :=
  mulLeft_mem_diffOpOfOrderLE_zero k b

/-- For `X = kⁿ` with `k` infinite, `I(X) = 0` and `𝒜 = D(n)`. -/
theorem diffOpStabilizer_vanishingIdeal_univ (K : Type*) [Field K] [Infinite K] (σ : Type*) :
    Ideal.diffOpStabilizer K (vanishingIdeal K (Set.univ : Set (σ → K))) =
      differentialOperators K (MvPolynomial σ K) := by
  have h0 : vanishingIdeal K (Set.univ : Set (σ → K)) = ⊥ := eq_bot_iff.2 fun p hp =>
    (Submodule.mem_bot _).2 <| MvPolynomial.funext fun x =>
      (mem_vanishingIdeal_iff.1 hp x (Set.mem_univ x)).trans (map_zero _).symm
  rw [h0]
  ext T
  exact ⟨fun h => h.1, fun h => ⟨h, fun f hf => by
    rw [(Submodule.mem_bot _).1 hf, map_zero]; exact zero_mem _⟩⟩

/-- For `X = {0} ⊆ k`, `∂` does not preserve `I(X) = (X)`: `∂ ∉ 𝒜` (as `∂ X = 1`). -/
theorem pderiv_not_mem_diffOpStabilizer (K : Type*) [Field K] :
    (pderiv 0 : Derivation K (MvPolynomial (Fin 1) K) _).toLinearMap ∉
      Ideal.diffOpStabilizer K (vanishingIdeal K ({0} : Set (Fin 1 → K))) := fun h => by
  have hX : (X 0 : MvPolynomial (Fin 1) K) ∈ vanishingIdeal K ({0} : Set (Fin 1 → K)) :=
    mem_vanishingIdeal_iff.2 fun x hx => by rw [Set.mem_singleton_iff.1 hx]; simp
  have := mem_vanishingIdeal_iff.1 (h.2 (X 0) hX) 0 rfl
  simp [Derivation.coeFn_coe] at this

/-- The polynomial ring acts in `𝒜`: multiplication by any `b` preserves every ideal. -/
theorem mulLeft_mem_diffOpStabilizer {A : Type*} [CommRing A] [Algebra k A] (I : Ideal A)
    (b : A) : LinearMap.mulLeft k b ∈ Ideal.diffOpStabilizer k I :=
  ⟨⟨0, mulLeft_mem_diffOpOfOrderLE_zero k b⟩, fun _ hf => I.mul_mem_left b hf⟩

/-- The inherited filtration of `𝒜` vanishes in degree `-1`. -/
theorem diffOpStabilizerFiltration_neg_one {A : Type*} [CommRing A] [Algebra k A]
    (I : Ideal A) : Ideal.diffOpStabilizerFiltration k I (-1) = ⊥ := by
  have h : orderFiltration k A (-1) = ⊥ := rfl
  rw [Ideal.diffOpStabilizerFiltration, h, Submodule.comap_bot]
  exact LinearMap.ker_eq_bot_of_injective (Subalgebra.inclusion_injective
    (fun _ hT => hT.1 : Ideal.diffOpStabilizer k I ≤ differentialOperators k A))

/-- Multiplication by an element of `I` lies in `J(X)`. -/
theorem mulLeft_mem_diffOpVanishing {A : Type*} [CommRing A] [Algebra k A] (I : Ideal A)
    {b : A} (hb : b ∈ I) :
    (⟨_, mulLeft_mem_diffOpStabilizer k I b⟩ : Ideal.diffOpStabilizer k I) ∈
      Ideal.diffOpVanishing k I := by
  simp only [Ideal.diffOpVanishing, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
  exact fun f => I.mul_mem_right f hb

/-- For `X ≠ ∅` (`I ≠ A`) the identity is not in `J(X)`. -/
theorem one_not_mem_diffOpVanishing {A : Type*} [CommRing A] [Algebra k A] (I : Ideal A)
    (hI : I ≠ ⊤) : (1 : Ideal.diffOpStabilizer k I) ∉ Ideal.diffOpVanishing k I := fun h => by
  simp only [Ideal.diffOpVanishing, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at h
  exact hI ((Ideal.eq_top_iff_one I).2 (h 1))

/-- Degenerate cases: `J(A) = 𝒜` (`X = ∅`, `I = A`) and `J(0) = 0` (`I = 0`). -/
theorem diffOpVanishing_top_and_bot (A : Type*) [CommRing A] [Algebra k A] :
    Ideal.diffOpVanishing k (⊤ : Ideal A) = ⊤ ∧ Ideal.diffOpVanishing k (⊥ : Ideal A) = ⊥ := by
  refine ⟨_root_.eq_top_iff.2 fun T _ => ?_, _root_.eq_bot_iff.2 fun T hT => ?_⟩
  · simp only [Ideal.diffOpVanishing, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
    exact fun _ => Submodule.mem_top
  · simp only [Ideal.diffOpVanishing, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq,
      Submodule.mem_bot] at hT
    rw [TwoSidedIdeal.mem_bot]
    exact Subtype.ext (LinearMap.ext hT)

/-- Lemma 1.1 at order one: for `X = {0} ⊆ k`, `I(X) = (X₀)`, the operator `X∂` (coefficient
`X₀ ∈ I(X)`) lies in `J(X)`, while `∂X = X∂ + 1` (coefficient `1 ∉ I(X)`) lies in `𝒜` but not
in `J(X)`. -/
theorem exists_xd_mem_dx_not_mem_diffOpVanishing (K : Type*) [Field K] :
    ∃ xd dx : Ideal.diffOpStabilizer K (vanishingIdeal K ({0} : Set (Fin 1 → K))),
      xd.1 = LinearMap.mulLeft K (X 0) * (pderiv 0 : Derivation K _ _).toLinearMap ∧
      dx.1 = (pderiv 0 : Derivation K _ _).toLinearMap * LinearMap.mulLeft K (X 0) ∧
      xd ∈ Ideal.diffOpVanishing K _ ∧ dx ∉ Ideal.diffOpVanishing K _ := by
  set I := vanishingIdeal K ({0} : Set (Fin 1 → K))
  have hX (g : MvPolynomial (Fin 1) K) : X 0 * g ∈ I :=
    mem_vanishingIdeal_iff.2 fun x hx => by rw [Set.mem_singleton_iff.1 hx]; simp
  have hxd : LinearMap.mulLeft K (X 0) * (pderiv 0 : Derivation K _ _).toLinearMap ∈
      Ideal.diffOpStabilizer K I :=
    ⟨mul_mem ⟨0, mulLeft_mem_diffOpOfOrderLE_zero K (X 0)⟩ (pderiv_mem_differentialOperators K 0),
      fun f _ => hX _⟩
  have hdx : (pderiv 0 : Derivation K _ _).toLinearMap * LinearMap.mulLeft K (X 0) ∈
      Ideal.diffOpStabilizer K I := by
    refine ⟨mul_mem (pderiv_mem_differentialOperators K 0)
      ⟨0, mulLeft_mem_diffOpOfOrderLE_zero K (X 0)⟩, fun f hf => ?_⟩
    have h0 := mem_vanishingIdeal_iff.1 hf 0 rfl
    refine mem_vanishingIdeal_iff.2 fun x hx => ?_
    rw [Set.mem_singleton_iff.1 hx]
    simpa [Derivation.coeFn_coe, Derivation.leibniz] using h0
  refine ⟨⟨_, hxd⟩, ⟨_, hdx⟩, rfl, rfl, ?_, fun h => ?_⟩
  · simp only [Ideal.diffOpVanishing, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
    exact fun f => hX _
  · simp only [Ideal.diffOpVanishing, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at h
    have := mem_vanishingIdeal_iff.1 (h 1) 0 rfl
    simp [Derivation.coeFn_coe] at this

/-- `Φ(T)(r f) = r(T f)` for `T ∈ 𝒜` and the restriction `r : A → A/I`. -/
theorem diffOpQuotientHom_apply_mk {A : Type*} [CommRing A] [Algebra k A] (I : Ideal A)
    (T : Ideal.diffOpStabilizer k I) (a : A) :
    (Ideal.diffOpQuotientHom k I (T : Ideal.diffOpQuotient k I)).1 (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk I (T.1 a) :=
  rfl

/-- `Φ : 𝒜/J(X) → D(X)` is injective (`J(X)` is the kernel of `φ`). -/
theorem diffOpQuotientHom_injective {A : Type*} [CommRing A] [Algebra k A] (I : Ideal A) :
    Function.Injective (Ideal.diffOpQuotientHom k I) := by
  intro x y hxy
  obtain ⟨S, rfl⟩ := RingCon.mk'_surjective _ x
  obtain ⟨T, rfl⟩ := RingCon.mk'_surjective _ y
  simp only [RingCon.coe_mk'] at hxy ⊢
  refine (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ S T).2 ?_)
  simp only [Ideal.diffOpVanishing, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
  intro f
  have h := congrArg (fun φ : differentialOperators k (A ⧸ I) => φ.1 (Ideal.Quotient.mk I f)) hxy
  exact Ideal.Quotient.eq.1 (show Ideal.Quotient.mk I (S.1 f) = Ideal.Quotient.mk I (T.1 f) from h)

/-- For `X = ∅` (`I = A`), `J = 𝒜` and `D = 𝒜/J` is the zero ring. -/
theorem subsingleton_diffOpQuotient_top (A : Type*) [CommRing A] [Algebra k A] :
    Subsingleton (Ideal.diffOpQuotient k (⊤ : Ideal A)) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨S, rfl⟩ := RingCon.mk'_surjective _ x
  obtain ⟨T, rfl⟩ := RingCon.mk'_surjective _ y
  simp only [RingCon.coe_mk']
  refine (RingCon.eq _).2 ((TwoSidedIdeal.rel_iff _ S T).2 ?_)
  simp only [Ideal.diffOpVanishing, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
  exact fun _ => Submodule.mem_top

/-- The quotient filtration of `D` vanishes in degree `-1`. -/
theorem diffOpQuotientFiltration_neg_one {A : Type*} [CommRing A] [Algebra k A] (I : Ideal A) :
    Ideal.diffOpQuotientFiltration k I (-1) = ⊥ := by
  rw [Ideal.diffOpQuotientFiltration, diffOpStabilizerFiltration_neg_one, Submodule.map_bot]

end Algebra

namespace AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [CommRing k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {V W : X.Modules}

/-- A morphism of `𝒪_X`-modules is a differential morphism of order `≤ 0`. -/
theorem isDifferentialMorphismOfOrderLE_zero_mapPresheaf (φ : V ⟶ W) :
    IsDifferentialMorphismOfOrderLE f 0 φ.mapPresheaf := by
  refine ⟨fun U c v => Hom.app_smul φ _ v, fun U a => ?_⟩
  ext v
  simp [AddMonoidHom.iteratedSmulCommutator, AddMonoidHom.smulCommutator]

/-- A differential morphism of order `≤ 0` commutes with multiplication by every section. -/
theorem smul_comm_of_isDifferentialMorphismOfOrderLE_zero {T : V.presheaf ⟶ W.presheaf}
    (hT : IsDifferentialMorphismOfOrderLE f 0 T) (U : X.Opens) (a : Γ(X, U)) (v : Γ(V, U)) :
    (T.app (op U)).hom (a • v) = a • (T.app (op U)).hom v := by
  have h := DFunLike.congr_fun (hT.2 U fun _ => a) v
  simpa [AddMonoidHom.iteratedSmulCommutator, AddMonoidHom.smulCommutator, sub_eq_zero] using h

/-- `F_{-1} Diff(V, W) = 0`. -/
theorem differentialMorphismFiltration_neg_one :
    differentialMorphismFiltration f V W (-1) = ⊥ :=
  rfl

/-- A morphism of `𝒪_X`-modules lies in `F_0 Diff(V, W)` and in `Diff(V, W)`. -/
theorem mapPresheaf_mem_differentialMorphismFiltration_zero (φ : V ⟶ W) :
    φ.mapPresheaf ∈ differentialMorphismFiltration f V W 0 ∧
      φ.mapPresheaf ∈ differentialMorphisms f V W :=
  have h : φ.mapPresheaf ∈ differentialMorphismFiltration f V W 0 :=
    isDifferentialMorphismOfOrderLE_zero_mapPresheaf f φ
  ⟨h, AddSubgroup.mem_iSup_of_mem 0 h⟩

private lemma iteratedSmulCommutator_eq_zero_succ {S M N : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] [AddCommGroup N] [Module S N] (m : ℕ) : ∀ T : M →+ N,
    (∀ a : Fin (m + 1) → S, AddMonoidHom.iteratedSmulCommutator a T = 0) →
      ∀ a : Fin (m + 2) → S, AddMonoidHom.iteratedSmulCommutator a T = 0 := by
  induction m with
  | zero =>
    intro T h a
    change AddMonoidHom.iteratedSmulCommutator (Fin.tail a)
      (AddMonoidHom.smulCommutator (a 0) T) = 0
    rw [show AddMonoidHom.smulCommutator (a 0) T = 0 from h fun _ => a 0, map_zero]
  | succ m ih =>
    intro T h a
    refine ih (AddMonoidHom.smulCommutator (a 0) T) (fun b => ?_) (Fin.tail a)
    have := h (Fin.cons (a 0) b)
    rwa [AddMonoidHom.iteratedSmulCommutator, Fin.cons_zero, Fin.tail_cons] at this

/-- The filtration is increasing: `F_p Diff(V, W) ⊆ F_{p+1} Diff(V, W)` for every `p : ℤ`. -/
theorem differentialMorphismFiltration_le_succ (p : ℤ) :
    differentialMorphismFiltration f V W p ≤ differentialMorphismFiltration f V W (p + 1) := by
  cases p with
  | ofNat n =>
    exact fun T hT => ⟨hT.1, fun U a => iteratedSmulCommutator_eq_zero_succ n _ (hT.2 U) a⟩
  | negSucc n =>
    intro T hT
    rw [show T = 0 from (AddSubgroup.mem_bot).1 hT]
    exact zero_mem _

private lemma exists_isDifferentialMorphismOfOrderLE_iff (T : V.presheaf ⟶ W.presheaf) :
    (∃ n, IsDifferentialMorphismOfOrderLE f n T) ↔ T ∈ differentialMorphisms f V W := by
  rw [differentialMorphisms, AddSubgroup.mem_iSup_of_directed
    (monotone_int_of_le_succ (differentialMorphismFiltration_le_succ f)).directed_le]
  refine ⟨fun ⟨n, hn⟩ => ⟨n, hn⟩, fun ⟨p, hp⟩ => ?_⟩
  cases p with
  | ofNat n => exact ⟨n, hp⟩
  | negSucc n =>
    rw [show T = 0 from (AddSubgroup.mem_bot).1 hp]
    exact ⟨0, (differentialMorphismFiltration f V W 0).zero_mem⟩

/-- The sections of `𝒟iff(V, W)` over `X` are exactly `Diff(V, W)`: a morphism `T : V → W` of
abelian presheaves, seen as a section of `presheafHom` over `⊤`, lies in `𝒟iff(V, W)(X)` if and
only if `T ∈ Diff(V, W)` (so a `T` that fails `k`-linearity or has infinite order is excluded). -/
theorem whiskerLeft_mem_differentialMorphismSheaf_top_iff (T : V.presheaf ⟶ W.presheaf) :
    Functor.whiskerLeft (Over.forget (⊤ : X.Opens)).op T ∈
        (differentialMorphismSheaf f V W).obj (op ⊤) ↔
      T ∈ differentialMorphisms f V W := by
  rw [← exists_isDifferentialMorphismOfOrderLE_iff]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨n, fun U c v => (h (Over.mk (homOfLE le_top))).1 c v,
      fun U a => (h (Over.mk (homOfLE le_top))).2 a⟩
  · rintro ⟨n, hT⟩
    exact ⟨n, fun U' => ⟨fun c v => hT.1 U'.left c v, fun a => hT.2 U'.left a⟩⟩

/-- A morphism `φ : V ⟶ W` of `𝒪_X`-modules is a global section of `𝒟iff(V, W)`. -/
theorem whiskerLeft_mapPresheaf_mem_differentialMorphismSheaf_top (φ : V ⟶ W) :
    Functor.whiskerLeft (Over.forget (⊤ : X.Opens)).op φ.mapPresheaf ∈
      (differentialMorphismSheaf f V W).obj (op ⊤) :=
  (whiskerLeft_mem_differentialMorphismSheaf_top_iff f _).2
    (mapPresheaf_mem_differentialMorphismFiltration_zero f φ).2

/-- Degenerate case `U = ∅`: all sections of `presheafHom` over `⊥` lie in `𝒟iff(V, W)`
(every `W(U')` with `U' ≤ ⊥` is zero). -/
theorem differentialMorphismSheaf_obj_bot :
    (differentialMorphismSheaf f V W).obj (op ⊥) = Set.univ := by
  refine Set.eq_univ_of_forall fun s => ⟨0, fun U' => ?_⟩
  have : Subsingleton Γ(W, U'.left) := AddCommGrpCat.isZero_iff_subsingleton.1
    (TopCat.Sheaf.isTerminalOfEqEmpty ⟨W.presheaf, W.isSheaf⟩
      (le_bot_iff.1 (leOfHom U'.hom))).isZero
  exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ => AddMonoidHom.ext fun _ => Subsingleton.elim _ _⟩

end AlgebraicGeometry.Scheme.Modules
