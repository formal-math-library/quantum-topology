import Canon.RepresentationTheory.GeometricLanglands.Satake.Family
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open WithConv HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian

namespace SatakeFamilySanity

section CommRing

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  {HN : Type*} [CommRing HN] [HopfAlgebra k HN]

/-- For `N = G` the semi-infinite orbit `G(K)·L_λ` is all of `Gr_G`. -/
theorem semiInfiniteOrbit_id (lam : H →ₐc[k] LaurentPolynomial k) :
    semiInfiniteOrbit k H (BialgHom.id k H) lam = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  induction z using QuotientGroup.induction_on with
  | H g =>
    refine ⟨g * (tPow k H lam)⁻¹, ?_⟩
    have hid : Points.comap k (BialgHom.id k H) (LaurentSeries k) (g * (tPow k H lam)⁻¹) =
        g * (tPow k H lam)⁻¹ := Units.ext rfl
    dsimp only
    rw [hid, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right]

/-- For the trivial subgroup `N = 1` the semi-infinite orbit is the single point
`L_λ = t^λ G(O)`. -/
theorem semiInfiniteOrbit_counit (lam : H →ₐc[k] LaurentPolynomial k) :
    semiInfiniteOrbit k H (Bialgebra.counitBialgHom k H) lam =
      {(QuotientGroup.mk (tPow k H lam) : AffineGrassmannian k H k)} := by
  have hs : Subsingleton (LoopGroup k k k) :=
    ⟨fun a b => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩
  ext z
  refine ⟨?_, fun hz => ⟨1, by simp only [Set.mem_singleton_iff.mp hz, map_one, one_smul]⟩⟩
  rintro ⟨g, rfl⟩
  simp only [Subsingleton.elim g 1, map_one, one_smul, Set.mem_singleton_iff]

/-- MV (3.2): the base point `L_λ = t^λ G(O)` lies in `S_λ = N(K)·L_λ`, for every subgroup
`N → G`. -/
theorem mem_semiInfiniteOrbit_self (qN : H →ₐc[k] HN) (lam : H →ₐc[k] LaurentPolynomial k) :
    (QuotientGroup.mk (tPow k H lam) : AffineGrassmannian k H k) ∈
      semiInfiniteOrbit k H qN lam :=
  ⟨1, by simp only [map_one, one_smul]⟩

variable {k H} {X : Type*} {Λ : Type*} [AddCommMonoid Λ]

variable (k H X) in
/-- `Gr_{X⁰}` is a point: `X⁰` is a point and its fibre is the empty product. -/
theorem subsingleton_beilinsonDrinfeldPoint_zero :
    Subsingleton (BeilinsonDrinfeldPoint k H X 0) := by
  refine ⟨fun ⟨x, z⟩ ⟨x', z'⟩ => ?_⟩
  obtain rfl : x = x' := Subsingleton.elim _ _
  obtain rfl : z = z' := funext fun ⟨_, i, _⟩ => i.elim0
  rfl

/-- Over `X⁰`, `S_ν(X⁰)` is the whole point if `ν = 0` and empty otherwise: the only partition is
the empty one, of sum `0`. -/
theorem mem_familySemiInfiniteOrbit_zero_iff (qN : H →ₐc[k] HN)
    (cochar : Λ → H →ₐc[k] LaurentPolynomial k) (ν : Λ) (p : BeilinsonDrinfeldPoint k H X 0) :
    p ∈ familySemiInfiniteOrbit X 0 qN cochar ν ↔ ν = 0 := by
  have : IsEmpty (Set.range p.1) := ⟨fun ⟨_, i, _⟩ => i.elim0⟩
  unfold familySemiInfiniteOrbit
  rw [Set.mem_ofPred_eq]
  refine ⟨fun ⟨ν', h, _⟩ => ?_, fun h => ⟨isEmptyElim, ?_, isEmptyElim⟩⟩
  · rw [finsum_of_isEmpty] at h
    exact h.symm
  · rw [finsum_of_isEmpty, h]

/-- Over the small diagonal `x = (y, …, y)` of `X^{n+1}` the fibre of `Gr_{X^{n+1}}` is the single
factor `Gr_y`, and there `S_ν(X^{n+1})` is `S_ν`. -/
theorem mem_familySemiInfiniteOrbit_const_iff {n : ℕ} (qN : H →ₐc[k] HN)
    (cochar : Λ → H →ₐc[k] LaurentPolynomial k) (ν : Λ) (y : X)
    (z : Set.range (fun _ : Fin (n + 1) => y) → AffineGrassmannian k H k) :
    (⟨fun _ => y, z⟩ : BeilinsonDrinfeldPoint k H X (n + 1)) ∈
        familySemiInfiniteOrbit X (n + 1) qN cochar ν ↔
      z ⟨y, 0, rfl⟩ ∈ semiInfiniteOrbit k H qN (cochar ν) := by
  have hy : ∀ w : Set.range (fun _ : Fin (n + 1) => y), w = ⟨y, 0, rfl⟩ := by
    rintro ⟨_, i, rfl⟩
    rfl
  unfold familySemiInfiniteOrbit
  rw [Set.mem_ofPred_eq]
  refine ⟨fun ⟨ν', hsum, hmem⟩ => ?_, fun h => ⟨fun _ => ν, ?_, fun w => ?_⟩⟩
  · rw [finsum_eq_single ν' ⟨y, 0, rfl⟩ fun w hw => absurd (hy w) hw] at hsum
    rw [← hsum]
    exact hmem _
  · exact finsum_eq_single _ ⟨y, 0, rfl⟩ fun w hw => absurd (hy w) hw
  · rw [hy w]
    exact h

/-- Every tuple `(L_{ν'(y)})_y` of torus-fixed points with `Σ_y ν'(y) = ν` lies in `S_ν(Xⁿ)`: the
tuple description of `C_ν` is contained in `S_ν(Xⁿ)`. -/
theorem fixedTuple_mem_familySemiInfiniteOrbit {n : ℕ} (qN : H →ₐc[k] HN)
    (cochar : Λ → H →ₐc[k] LaurentPolynomial k) (ν : Λ) (x : Fin n → X) (ν' : Set.range x → Λ)
    (h : ∑ᶠ y, ν' y = ν) :
    (⟨x, fun y => QuotientGroup.mk (tPow k H (cochar (ν' y)))⟩ : BeilinsonDrinfeldPoint k H X n) ∈
      familySemiInfiniteOrbit X n qN cochar ν :=
  ⟨ν', h, fun _ => ⟨1, by simp only [map_one, one_smul]⟩⟩

variable (k) in
/-- `𝔾_m` through the identity cocharacter: `η(s) ∈ 𝔾_m(k)` is `s`, i.e. the point `η(s)` sends the
coordinate `T` to `s`. -/
theorem cocharacterPoint_id_T (s : kˣ) :
    (cocharacterPoint k (LaurentPolynomial k) (BialgHom.id k _) s :
      WithConv (LaurentPolynomial k →ₐ[k] k)).ofConv (LaurentPolynomial.T 1) = s := by
  change LaurentPolynomial.eval₂ (RingHom.id k) s (LaurentPolynomial.T 1) = s
  rw [LaurentPolynomial.eval₂_T, zpow_one]

variable (k H) in
/-- `η(1) = 1`: the point `η(s)` at the unit of `𝔾_m(k)` is the unit of `G(k)`. -/
theorem cocharacterPoint_one (η : H →ₐc[k] LaurentPolynomial k) :
    cocharacterPoint k H η 1 = 1 := by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => ?_))
  change LaurentPolynomial.eval₂ (RingHom.id k) 1 (η h) =
    algebraMap k k (Coalgebra.counit h)
  rw [← CoalgHomClass.counit_comp_apply η h]
  generalize η h = p
  let e : LaurentPolynomial k →ₐ[k] k :=
    { LaurentPolynomial.eval₂ (RingHom.id k) (1 : kˣ) with
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, ← LaurentPolynomial.C_eq_algebraMap,
          OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
          LaurentPolynomial.eval₂_C, RingHom.id_apply, Algebra.algebraMap_self] }
  have he : e = (Algebra.ofId k k).comp (Bialgebra.counitAlgHom k _) := by
    refine AddMonoidAlgebra.algHom_ext (fun m => ?_) (AlgHom.ext fun r => ?_)
    · change LaurentPolynomial.eval₂ (RingHom.id k) (1 : kˣ) (LaurentPolynomial.T m) = _
      rw [LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, AlgHom.comp_apply,
        Bialgebra.counitAlgHom_apply, AddMonoidAlgebra.counit_single]
      exact (map_one (Algebra.ofId k k)).symm
    · change e (algebraMap k _ r) =
        ((Algebra.ofId k k).comp (Bialgebra.counitAlgHom k _)) (algebraMap k _ r)
      rw [AlgHom.commutes, AlgHom.commutes]
  exact congrArg (fun f : LaurentPolynomial k →ₐ[k] k => f p) he

variable (k H) in
/-- `η(st) = η(s) η(t)`: `s ↦ η(s)` is a group homomorphism `𝔾_m(k) → G(k)` (`η` is a map of
bialgebras). -/
theorem cocharacterPoint_mul (η : H →ₐc[k] LaurentPolynomial k) (s t : kˣ) :
    cocharacterPoint k H η (s * t) = cocharacterPoint k H η s * cocharacterPoint k H η t := by
  let e : kˣ → (LaurentPolynomial k →ₐ[k] k) := fun u =>
    { LaurentPolynomial.eval₂ (RingHom.id k) u with
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, ← LaurentPolynomial.C_eq_algebraMap,
          OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
          LaurentPolynomial.eval₂_C, RingHom.id_apply, Algebra.algebraMap_self] }
  have he : ∀ u, (cocharacterPoint k H η u).val.ofConv = (e u).comp (η : H →ₐ[k] _) :=
    fun _ => rfl
  have hmul : e (s * t) = (toConv (e s) * toConv (e t)).ofConv := by
    refine AddMonoidAlgebra.algHom_ext (fun m => ?_) (AlgHom.ext fun r => ?_)
    · rw [AddMonoidAlgebra.convMul_algHom_single_one]
      change LaurentPolynomial.eval₂ (RingHom.id k) (s * t) (LaurentPolynomial.T m) =
        LaurentPolynomial.eval₂ (RingHom.id k) s (LaurentPolynomial.T m) *
          LaurentPolynomial.eval₂ (RingHom.id k) t (LaurentPolynomial.T m)
      rw [LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T,
        mul_zpow, Units.val_mul]
    · change (e (s * t)) (algebraMap k _ r) =
        (toConv (e s) * toConv (e t)).ofConv (algebraMap k _ r)
      rw [AlgHom.commutes, AlgHom.commutes]
  refine Units.ext (WithConv.ofConv_injective ?_)
  rw [Units.val_mul, he, hmul]
  exact AlgHom.convMul_comp_bialgHom_distrib _ _ η

/-- The unit `1 ∈ 𝔾_m(k)` acts trivially on `Gr_{Xⁿ}`. -/
theorem gmSmul_one {n : ℕ} (η : H →ₐc[k] LaurentPolynomial k)
    (p : BeilinsonDrinfeldPoint k H X n) : gmSmul η 1 p = p := by
  refine Sigma.ext rfl (heq_of_eq (funext fun y => ?_))
  change ArcGroup.toLoopGroup k H k (pointsMap k H (Algebra.ofId k (PowerSeries k))
    (cocharacterPoint k H η 1)) • p.2 y = p.2 y
  rw [cocharacterPoint_one, map_one, map_one, one_smul]

/-- The action law: `(st)·p = s·(t·p)` on `Gr_{Xⁿ}`. -/
theorem gmSmul_mul {n : ℕ} (η : H →ₐc[k] LaurentPolynomial k) (s t : kˣ)
    (p : BeilinsonDrinfeldPoint k H X n) :
    gmSmul η (s * t) p = gmSmul η s (gmSmul η t p) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun y => ?_))
  change ArcGroup.toLoopGroup k H k (pointsMap k H (Algebra.ofId k (PowerSeries k))
      (cocharacterPoint k H η (s * t))) • p.2 y =
    ArcGroup.toLoopGroup k H k (pointsMap k H (Algebra.ofId k (PowerSeries k))
      (cocharacterPoint k H η s)) • ArcGroup.toLoopGroup k H k (pointsMap k H
        (Algebra.ofId k (PowerSeries k)) (cocharacterPoint k H η t)) • p.2 y
  rw [cocharacterPoint_mul, map_mul, map_mul, mul_smul]

end CommRing

section Field

variable {k : Type*} [Field k] [Infinite k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {HN : Type*} [CommRing HN] [HopfAlgebra k HN] {X : Type*} {Λ : Type*} [AddCommMonoid Λ]

/-- The tuple of base points `(G(O), …, G(O))` over any `x ∈ Xⁿ` is fixed by `𝔾_m`: the constant
loops `η(s)` lie in `G(O)`. -/
theorem basePoint_mem_familyFixedPoints {n : ℕ} (η : H →ₐc[k] LaurentPolynomial k)
    (x : Fin n → X) :
    (⟨x, fun _ => QuotientGroup.mk 1⟩ : BeilinsonDrinfeldPoint k H X n) ∈
      familyFixedPoints X n η := fun s => by
  refine Sigma.ext rfl (heq_of_eq (funext fun _ => ?_))
  let c := pointsMap k H (Algebra.ofId k (PowerSeries k)) (cocharacterPoint k H η s)
  show ArcGroup.toLoopGroup k H k c • (QuotientGroup.mk 1 : AffineGrassmannian k H k) =
    QuotientGroup.mk 1
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  exact QuotientGroup.eq.mpr ⟨c⁻¹, by simp only [map_inv, mul_one]⟩

/-- Over `X⁰`, `C_ν` is the point if `ν = 0` and empty otherwise (the fixed locus is the whole
point, and `C_ν ⊆ S_ν(X⁰)`). -/
theorem mem_familyFixedLocus_zero_iff (qN : H →ₐc[k] HN)
    (cochar : Λ → H →ₐc[k] LaurentPolynomial k) (η : H →ₐc[k] LaurentPolynomial k) (ν : Λ)
    (p : BeilinsonDrinfeldPoint k H X 0) :
    p ∈ familyFixedLocus X 0 qN cochar η ν ↔ ν = 0 := by
  have := subsingleton_beilinsonDrinfeldPoint_zero k H X
  unfold familyFixedLocus
  rw [Set.mem_inter_iff, mem_familySemiInfiniteOrbit_zero_iff]
  exact ⟨And.right, fun h => ⟨fun _ => Subsingleton.elim _ _, h⟩⟩

/-- Admission for `n ≥ 1`: for `N = G` (`S_0(Xⁿ⁺¹)` is everything over `x`) the tuple of base
points `(G(O), …, G(O))` over any `x ∈ X^{n+1}` lies in `C_0`. -/
theorem basePoint_mem_familyFixedLocus_succ {n : ℕ}
    (cochar : Λ → H →ₐc[k] LaurentPolynomial k) (η : H →ₐc[k] LaurentPolynomial k)
    (x : Fin (n + 1) → X) :
    (⟨x, fun _ => QuotientGroup.mk 1⟩ : BeilinsonDrinfeldPoint k H X (n + 1)) ∈
      familyFixedLocus X (n + 1) (BialgHom.id k H) cochar η 0 :=
  ⟨basePoint_mem_familyFixedPoints η x, fun _ => 0, finsum_zero, fun _ => by
    rw [semiInfiniteOrbit_id]
    exact Set.mem_univ _⟩

end Field

section GL2

open ReductivePinningSanity.GL2 (GL2 liftGL2 liftGL2_x torusGL2 torusAlgHom torusAlgHom_x mul_val
  ofAlgHom_val)

variable (k : Type) [Field k]

/-- The cocharacter `η = diag(T, T⁻¹)` of `GL₂`: the diagonal torus followed by the cocharacter
`(1, -1)` of `X = Hom(ℤ², ℤ)`. -/
def diagCocharGL2 : GL2 k →ₐc[k] LaurentPolynomial k :=
  (AddMonoidAlgebra.mapDomainBialgHom k
    (LinearMap.applyₗ ((1, -1) : ℤ × ℤ) : Module.Dual ℤ (ℤ × ℤ) →ₗ[ℤ] ℤ).toAddMonoidHom).comp
    (torusGL2 k)

/-- `diag(T, T⁻¹)` on the matrix coefficients. -/
theorem diagCocharGL2_x (i j : Fin 2) :
    diagCocharGL2 k (ReductivePinningSanity.GL2.x i j) =
      ![![LaurentPolynomial.T 1, 0], ![0, LaurentPolynomial.T (-1)]] i j := by
  change AddMonoidAlgebra.mapDomainBialgHom k _ (torusAlgHom k
    (ReductivePinningSanity.GL2.x i j)) = _
  rw [torusAlgHom_x]
  fin_cases i <;> fin_cases j <;>
    simp only [Int.reduceNeg, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, AddMonoidAlgebra.mapDomainBialgHom_single,
      LinearMap.toAddMonoidHom_coe, LinearMap.applyₗ_apply_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul, map_zero]

/-- The loop `[[1, t⁻¹], [0, 1]] ∈ GL₂(k((t)))`. -/
def upperLoopGL2 : LoopGroup k (GL2 k) k :=
  Points.ofAlgHom k (GL2 k) (liftGL2 ![![1, HahnSeries.single (-1) 1], ![0, 1]] (by
    simp only [Int.reduceNeg, Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_one, mul_zero, sub_zero,
      isUnit_iff_ne_zero, ne_eq, one_ne_zero, not_false_eq_true]))

/-- For `s² ≠ 1`, `η(s) = diag(s, s⁻¹)` moves `[[1, t⁻¹], [0, 1]]·G(O)`: otherwise
`g⁻¹ η(s) g ∈ G(O)`, whose `(0, 1)` entry `(s - s⁻¹) t⁻¹` has a pole. -/
theorem upperLoopGL2_not_fixed (s : kˣ) (hs : (s : k) ≠ ((s⁻¹ : kˣ) : k)) :
    ArcGroup.toLoopGroup k (GL2 k) k (pointsMap k (GL2 k) (Algebra.ofId k (PowerSeries k))
        (cocharacterPoint k (GL2 k) (diagCocharGL2 k) s)) •
        (QuotientGroup.mk (upperLoopGL2 k) : AffineGrassmannian k (GL2 k) k) ≠
      QuotientGroup.mk (upperLoopGL2 k) := by
  set c := ArcGroup.toLoopGroup k (GL2 k) k (pointsMap k (GL2 k)
    (Algebra.ofId k (PowerSeries k)) (cocharacterPoint k (GL2 k) (diagCocharGL2 k) s))
  intro h
  rw [MulAction.Quotient.smul_mk, smul_eq_mul] at h
  obtain ⟨a, ha⟩ := QuotientGroup.eq.mp h.symm
  have key : c * upperLoopGL2 k = upperLoopGL2 k * ArcGroup.toLoopGroup k (GL2 k) k a := by
    rw [ha, mul_inv_cancel_left]
  have hC : ∀ r : k, LaurentSeries.ofPowerSeriesAlgHom k k (Algebra.ofId k (PowerSeries k) r) =
      HahnSeries.single 0 r := fun r => by
    change HahnSeries.ofPowerSeries ℤ k (PowerSeries.C r) = _
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
  have hc : ∀ i j, c.val.ofConv (ReductivePinningSanity.GL2.x i j) =
      HahnSeries.single 0 (LaurentPolynomial.eval₂ (RingHom.id k) s
        (![![LaurentPolynomial.T 1, 0], ![0, LaurentPolynomial.T (-1)]] i j)) := fun i j => by
    rw [← hC, ← diagCocharGL2_x]
    rfl
  have hg : ∀ i j, (upperLoopGL2 k).val.ofConv (ReductivePinningSanity.GL2.x i j) =
      ![![1, HahnSeries.single (-1) 1], ![0, 1]] i j := fun i j => by
    rw [upperLoopGL2, ofAlgHom_val, liftGL2_x]
  have ha' : ∀ i j, (ArcGroup.toLoopGroup k (GL2 k) k a).val.ofConv
      (ReductivePinningSanity.GL2.x i j) =
      HahnSeries.ofPowerSeries ℤ k (a.val.ofConv (ReductivePinningSanity.GL2.x i j)) :=
    fun _ _ => rfl
  have h01 := congrArg
    (fun p => (p.val.ofConv (ReductivePinningSanity.GL2.x 0 1)).coeff (-1)) key
  have h11 := congrArg (fun p => (p.val.ofConv (ReductivePinningSanity.GL2.x 1 1)).coeff 0) key
  simp only [mul_val, Fin.sum_univ_two, hc, hg, ha'] at h01 h11
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Int.reduceNeg, Fin.isValue, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, LaurentPolynomial.eval₂_T, zpow_ofNat,
    pow_one, Matrix.cons_val_one, HahnSeries.single_mul_single, zero_add, mul_one, map_zero,
    add_zero, HahnSeries.coeff_single_same, one_mul, HahnSeries.coeff_add', Pi.add_apply,
    zero_mul, zpow_neg, Units.val_inv_eq_inv_val] at h01 h11
  rw [PowerSeries.coeff_coe, if_pos (by norm_num), HahnSeries.coeff_single_mul, sub_self,
    zero_add, one_mul, ← h11] at h01
  exact hs (by rw [Units.val_inv_eq_inv_val]; exact h01)

variable {k} [Infinite k] {X : Type*} {Λ : Type*} [AddCommMonoid Λ]

/-- Exclusion: over an infinite field, the tuple `([[1, t⁻¹], [0, 1]]·G(O), …)` over any
`x ∈ X^{n+1}` is not fixed by `𝔾_m` acting through `diag(T, T⁻¹)` (some `s ∈ kˣ` has `s² ≠ 1`). -/
theorem upperPoint_not_mem_familyFixedPoints {n : ℕ} (x : Fin (n + 1) → X) :
    (⟨x, fun _ => QuotientGroup.mk (upperLoopGL2 k)⟩ :
        BeilinsonDrinfeldPoint k (GL2 k) X (n + 1)) ∉
      familyFixedPoints X (n + 1) (diagCocharGL2 k) := by
  classical
  intro h
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  obtain ⟨h0, h1, hm1⟩ := hs
  have hu : ((Units.mk0 s h0 : kˣ) : k) ≠ (((Units.mk0 s h0)⁻¹ : kˣ) : k) := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    intro he
    have hsq : (s - 1) * (s + 1) = 0 := by
      linear_combination s * he + mul_inv_cancel₀ h0
    rcases mul_eq_zero.mp hsq with h' | h'
    · exact h1 (sub_eq_zero.mp h')
    · exact hm1 (eq_neg_of_add_eq_zero_left h')
  have hfix := h (Units.mk0 s h0)
  simp only [gmSmul, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hfix
  exact upperLoopGL2_not_fixed k _ hu (congrFun hfix ⟨x 0, 0, rfl⟩)

/-- Exclusion for `n ≥ 1`: for `N = G` the same tuple lies in `S_0(X^{n+1})` but not in `C_0`;
`C_ν` keeps only the `𝔾_m`-fixed part of `S_ν(X^{n+1})`. -/
theorem upperPoint_mem_familySemiInfiniteOrbit_not_mem_familyFixedLocus {n : ℕ}
    (cochar : Λ → GL2 k →ₐc[k] LaurentPolynomial k) (x : Fin (n + 1) → X) :
    (⟨x, fun _ => QuotientGroup.mk (upperLoopGL2 k)⟩ :
        BeilinsonDrinfeldPoint k (GL2 k) X (n + 1)) ∈
      familySemiInfiniteOrbit X (n + 1) (BialgHom.id k (GL2 k)) cochar 0 ∧
    (⟨x, fun _ => QuotientGroup.mk (upperLoopGL2 k)⟩ :
        BeilinsonDrinfeldPoint k (GL2 k) X (n + 1)) ∉
      familyFixedLocus X (n + 1) (BialgHom.id k (GL2 k)) cochar (diagCocharGL2 k) 0 :=
  ⟨⟨fun _ => 0, finsum_zero, fun _ => by
    rw [semiInfiniteOrbit_id]
    exact Set.mem_univ _⟩, fun h => upperPoint_not_mem_familyFixedPoints x h.1⟩

end GL2

end SatakeFamilySanity
