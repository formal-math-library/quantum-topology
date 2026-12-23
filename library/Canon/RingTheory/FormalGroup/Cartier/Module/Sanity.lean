import Canon.Lemmas.ComplementaryLemmas.AdditiveCurves
import Canon.RingTheory.FormalGroup.Cartier.Module
import Canon.RingTheory.FormalGroup.Cartier.Ring.Sanity
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.InitTail
import Mathlib.RingTheory.WittVector.Truncated

noncomputable section

open MvPowerSeries Filter Topology

universe u v w

namespace InfiniteDimFormalGroup.FGA.CartierRing

variable {A : Type u} [CommRing A]

/-- The one-point group is a topological group. -/
instance : IsTopologicalAddGroup PUnit.{w + 1} where
  continuous_add := continuous_of_const fun _ _ ↦ rfl
  continuous_neg := continuous_of_const fun _ _ ↦ rfl

/-- `Cart(A)` acts continuously on the one-point group. -/
instance : ContinuousSMul (CartierRing.{u, v} A) PUnit.{w + 1} :=
  ⟨continuous_of_const fun _ _ ↦ rfl⟩

/-- Degenerate case: the zero `Cart(A)`-module is reduced (`𝒞/𝒞² = 0` is free of rank `0`). -/
theorem isReduced_punit : IsReduced.{u, v, w} A PUnit.{w + 1} where
  add_smul _ _ _ := rfl
  zero_smul _ := rfl
  summable _ _ _ := summable_zero
  hasBasis := ⟨fun _ ↦ ⟨fun ht ↦ ⟨0, trivial, fun _ _ ↦ mem_of_mem_nhds ht⟩,
    fun ⟨_, _, hn⟩ ↦ Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ hn (zero_mem _)⟩⟩
  verschiebung_smul_mem_iff _ _ := iff_of_true (zero_mem _) (zero_mem _)
  exists_verschiebung_smul_sub_mem _ _ _ := ⟨0, zero_mem _⟩
  exists_basis := ⟨∅, fun _ ↦ ⟨0, zero_mem _⟩, fun _ _ ↦ Finsupp.ext fun j ↦ False.elim j.2⟩

/-- Non-instance: a reduced `Cart(A)`-module whose topology is discrete is zero (by (ii) some
`𝒞ⁿ` is `0`, and then (iii) forces `𝒞 = 𝒞² = 𝒞³ = ⋯ = 𝒞ⁿ`). -/
theorem subsingleton_of_discreteTopology (M : Type w) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [IsTopologicalAddGroup M] [DistribMulAction (CartierRing.{u, v} A) M]
    [ContinuousSMul (CartierRing.{u, v} A) M] (hM : IsReduced.{u, v, w} A M) :
    Subsingleton M := by
  have anti {n n' : ℕ} (h : n ≤ n') : vFiltration.{u, v} A M n' ≤ vFiltration.{u, v} A M n :=
    AddSubgroup.topologicalClosure_mono
      (iSup₂_le fun i hi ↦ le_iSup₂_of_le (f := fun (i : ℕ+) (_ : n ≤ (i : ℕ)) ↦
        (DistribSMul.toAddMonoidHom M (verschiebungOperator i : CartierRing.{u, v} A)).range)
        i (h.trans hi) le_rfl)
  have memV (m : ℕ+) (x : M) :
      (verschiebungOperator m : CartierRing.{u, v} A) • x ∈ vFiltration.{u, v} A M m :=
    AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_iSup_of_mem m
      (AddSubgroup.mem_iSup_of_mem le_rfl (AddMonoidHom.mem_range.mpr ⟨x, rfl⟩)))
  obtain ⟨n, -, hn⟩ := hM.hasBasis.mem_iff.mp
    ((isOpen_discrete {(0 : M)}).mem_nhds (Set.mem_singleton _))
  have all2 (x : M) : x ∈ vFiltration.{u, v} A M 2 := by
    refine (hM.verschiebung_smul_mem_iff n.succPNat x).mp ?_
    rw [Set.mem_singleton_iff.mp (hn (anti n.le_succ (memV n.succPNat x)))]
    exact zero_mem _
  have step (m : ℕ+) : vFiltration.{u, v} A M m ≤ vFiltration.{u, v} A M (m + 1) := fun y hy ↦ by
    obtain ⟨x, hx⟩ := hM.exists_verschiebung_smul_sub_mem m y hy
    simpa using sub_mem ((hM.verschiebung_smul_mem_iff m x).mpr (all2 x)) hx
  have chain (j : ℕ) : vFiltration.{u, v} A M 2 ≤ vFiltration.{u, v} A M (j + 2) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (step ⟨j + 2, by omega⟩)
  have h0 (z : M) : z = 0 :=
    Set.mem_singleton_iff.mp (hn (anti (Nat.le_add_right n 2) (chain n (all2 z))))
  exact ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩

section Reduced

variable {A : Type u} [CommRing A] {M : Type w} [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [DistribMulAction (CartierRing.{u, v} A) M]

/-- The groups `𝒞ⁿ` decrease. -/
private theorem vFiltration_anti {n n' : ℕ} (h : n ≤ n') :
    vFiltration.{u, v} A M n' ≤ vFiltration.{u, v} A M n :=
  AddSubgroup.topologicalClosure_mono
    (iSup₂_le fun i hi ↦ le_iSup₂_of_le (f := fun (i : ℕ+) (_ : n ≤ (i : ℕ)) ↦
      (DistribSMul.toAddMonoidHom M (verschiebungOperator i : CartierRing.{u, v} A)).range)
      i (h.trans hi) le_rfl)

/-- `V_m x` lies in `𝒞ᵐ`. -/
private theorem verschiebung_smul_mem (m : ℕ+) (x : M) :
    (verschiebungOperator m : CartierRing.{u, v} A) • x ∈ vFiltration.{u, v} A M m :=
  AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_iSup_of_mem m
    (AddSubgroup.mem_iSup_of_mem le_rfl (AddMonoidHom.mem_range.mpr ⟨x, rfl⟩)))

/-- `𝒞¹` is all of `𝒞`. -/
private theorem mem_vFiltration_one (x : M) : x ∈ vFiltration.{u, v} A M 1 := by
  have h := verschiebung_smul_mem.{u, v, w} (A := A) 1 x
  rwa [verschiebungOperator_one_and_homothetyOperator_one.1, one_smul] at h

/-- `V_m V_n = V_{mn}`. -/
private theorem verschiebungOperator_mul (m n : ℕ+) :
    (verschiebungOperator m : CartierRing.{u, v} A) * verschiebungOperator n =
      verschiebungOperator (m * n) := by
  unfold verschiebungOperator
  rw [compOperator_mul]
  congr 1
  refine Mor.ext (funext fun _ ↦ ?_)
  change (X () ^ (n : ℕ) : MvPowerSeries Unit A).subst (fun _ : Unit ↦ X () ^ (m : ℕ)) =
    X () ^ ((m * n : ℕ+) : ℕ)
  have hs : HasSubst fun _ : Unit ↦ (X () ^ (m : ℕ) : MvPowerSeries Unit A) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp [m.ne_zero]
  rw [← coe_substAlgHom hs, map_pow, coe_substAlgHom, subst_X hs, ← pow_mul, PNat.mul_coe]

/-- `V_m` maps `𝒞ⁿ` into `𝒞ᵐⁿ`. -/
private theorem verschiebung_smul_mem_mul [ContinuousSMul (CartierRing.{u, v} A) M] (m : ℕ+)
    {n : ℕ} {x : M} (hx : x ∈ vFiltration.{u, v} A M n) :
    (verschiebungOperator m : CartierRing.{u, v} A) • x ∈ vFiltration.{u, v} A M (m * n) := by
  have hV : Continuous (DistribSMul.toAddMonoidHom M
      (verschiebungOperator m : CartierRing.{u, v} A)) := continuous_const_smul _
  have hle : (⨆ (i : ℕ+) (_ : n ≤ (i : ℕ)), (DistribSMul.toAddMonoidHom M
      (verschiebungOperator i : CartierRing.{u, v} A)).range) ≤
        (vFiltration.{u, v} A M (m * n)).comap (DistribSMul.toAddMonoidHom M
          (verschiebungOperator m : CartierRing.{u, v} A)) := by
    refine iSup₂_le fun i hi ↦ ?_
    rintro _ ⟨y, rfl⟩
    rw [AddSubgroup.mem_comap, DistribSMul.toAddMonoidHom_apply, DistribSMul.toAddMonoidHom_apply,
      ← mul_smul, verschiebungOperator_mul]
    refine vFiltration_anti ?_ (verschiebung_smul_mem _ y)
    rw [PNat.mul_coe]
    exact Nat.mul_le_mul_left _ hi
  have hclosed : IsClosed (((vFiltration.{u, v} A M (m * n)).comap (DistribSMul.toAddMonoidHom M
      (verschiebungOperator m : CartierRing.{u, v} A)) : AddSubgroup M) : Set M) := by
    rw [AddSubgroup.coe_comap]
    exact (AddSubgroup.isClosed_topologicalClosure _).preimage hV
  exact AddSubgroup.mem_comap.1 (AddSubgroup.topologicalClosure_minimal _ hle hclosed hx)

variable [ContinuousSMul (CartierRing.{u, v} A) M]

/-- The groups `𝒞ⁿ` of a reduced module have intersection `0`. -/
private theorem eq_zero_of_forall_mem (hM : IsReduced.{u, v, w} A M) {x : M}
    (hx : ∀ n, x ∈ vFiltration.{u, v} A M (n + 1)) : x = 0 := by
  have := hM.t2Space
  by_contra h
  obtain ⟨n, -, hn⟩ := hM.hasBasis.mem_iff.mp (isOpen_compl_singleton.mem_nhds
    (show (0 : M) ∈ ({x} : Set M)ᶜ from fun h0 ↦ h h0.symm))
  exact hn (vFiltration_anti n.le_succ (hx n)) rfl

/-- (26.1.3): on a reduced module the operators `V_m` are injective. Here the Hausdorff property is
needed: by (iii) alone, `V_m x = 0` only puts `x` into every `𝒞ⁿ`. -/
theorem verschiebung_smul_injective (hM : IsReduced.{u, v, w} A M) (m : ℕ+) :
    Function.Injective fun x : M ↦ (verschiebungOperator m : CartierRing.{u, v} A) • x := by
  refine (injective_iff_map_eq_zero
    (DistribSMul.toAddMonoidHom M (verschiebungOperator m : CartierRing.{u, v} A))).2 fun x hx ↦
      eq_zero_of_forall_mem hM fun n ↦ ?_
  change (verschiebungOperator m : CartierRing.{u, v} A) • x = 0 at hx
  induction n with
  | zero => exact mem_vFiltration_one x
  | succ n ih =>
    obtain ⟨y, hy⟩ := hM.exists_verschiebung_smul_sub_mem n.succPNat x ih
    have h1 := verschiebung_smul_mem_mul.{u, v, w} m hy
    rw [smul_sub, hx, sub_zero, ← mul_smul, verschiebungOperator_mul] at h1
    have h2 := (hM.verschiebung_smul_mem_iff (m * n.succPNat) y).1
      (vFiltration_anti (by
        rw [PNat.mul_coe, mul_add, mul_one]
        exact Nat.add_le_add_left m.pos _) h1)
    have h3 := (hM.verschiebung_smul_mem_iff n.succPNat y).2 h2
    simpa using sub_mem h3 hy

/-- A reduced module of rank zero, that is, one with `𝒞 = 𝒞²`, is zero, like a formal group law of
dimension zero. -/
theorem subsingleton_of_rank_zero (hM : IsReduced.{u, v, w} A M)
    (h : ∀ x, x ∈ vFiltration.{u, v} A M 2) : Subsingleton M := by
  have key (x : M) : x = 0 := eq_zero_of_forall_mem hM fun n ↦ by
    induction n with
    | zero => exact mem_vFiltration_one x
    | succ n ih =>
      obtain ⟨y, hy⟩ := hM.exists_verschiebung_smul_sub_mem n.succPNat x ih
      simpa using sub_mem ((hM.verschiebung_smul_mem_iff n.succPNat y).2 (h y)) hy
  exact ⟨fun x y ↦ (key x).trans (key y).symm⟩

/-- (26.1.1): a reduced module is complete for the filtration by the `𝒞ⁿ`. A sequence `s` with
`s_{n+1} - s_n` in `𝒞ⁿ` has a limit, and only one. -/
theorem existsUnique_limit (hM : IsReduced.{u, v, w} A M) (s : ℕ → M)
    (hs : ∀ n, s (n + 1) - s n ∈ vFiltration.{u, v} A M n) :
    ∃! x, ∀ n, x - s n ∈ vFiltration.{u, v} A M n := by
  have := hM.t2Space
  choose! y hy using hM.exists_verschiebung_smul_sub_mem
  -- the partial sums `t n = Σ_{i < n} V_{i+1} z_i`, with `t n ≡ s (n + 1)` modulo `𝒞ⁿ⁺¹`
  let t : ℕ → M := fun n ↦ n.rec 0 fun n t ↦
    t + (verschiebungOperator n.succPNat : CartierRing.{u, v} A) • y n.succPNat (s (n + 2) - t)
  let z : ℕ → M := fun n ↦ y n.succPNat (s (n + 2) - t n)
  have ht (n : ℕ) : s (n + 1) - t n ∈ vFiltration.{u, v} A M (n + 1) := by
    induction n with
    | zero => exact mem_vFiltration_one _
    | succ n ih =>
      have h1 := hy n.succPNat (s (n + 2) - t n) (by
        have := add_mem (hs (n + 1)) ih
        rwa [sub_add_sub_cancel] at this)
      have h2 := neg_mem h1
      rw [neg_sub, sub_sub] at h2
      exact h2
  have hsum (n : ℕ) : t n = ∑ i ∈ Finset.range n,
      (verschiebungOperator i.succPNat : CartierRing.{u, v} A) • z i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ← ih]
  have h0 : Tendsto (fun i : ULift.{w} ℕ ↦
      (verschiebungOperator i.down.succPNat : CartierRing.{u, v} A)) cofinite (𝓝 0) := by
    refine tendsto_verschiebungOperator.comp (Tendsto.comp (g := Nat.succPNat) ?_
      (Nat.cofinite_eq_atTop ▸ ULift.down_injective.tendsto_cofinite))
    exact tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ PNat.coe_le_coe _ _ |>.1 (by
      rw [Nat.succPNat_coe]; omega)⟩
  obtain ⟨x, hx⟩ := hM.summable _ (fun i ↦ z i.down) h0
  have hx' : Tendsto t atTop (𝓝 x) := by
    have := (Equiv.ulift.symm.hasSum_iff.2 hx).tendsto_sum_nat
    simp only [funext hsum]
    exact this
  have hxt (n : ℕ) : x - t n ∈ vFiltration.{u, v} A M (n + 1) := by
    refine (AddSubgroup.isClosed_topologicalClosure _).mem_of_tendsto (hx'.sub_const (t n))
      (eventually_atTop.2 ⟨n, fun k hk ↦ ?_⟩)
    induction k, hk using Nat.le_induction with
    | base => rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      have h1 : t (k + 1) - t n = (verschiebungOperator k.succPNat : CartierRing.{u, v} A) • z k +
          (t k - t n) := by
        rw [hsum (k + 1), Finset.sum_range_succ, ← hsum, add_comm, add_sub_assoc]
      rw [h1]
      have h2 := verschiebung_smul_mem.{u, v, w} (A := A) k.succPNat (z k)
      rw [Nat.succPNat_coe] at h2
      exact add_mem (vFiltration_anti (Nat.succ_le_succ hk) h2) ih
  have hxs (n : ℕ) : x - s n ∈ vFiltration.{u, v} A M n := by
    rcases n with _ | n
    · exact vFiltration_anti zero_le_one (mem_vFiltration_one _)
    · simpa using sub_mem (hxt n) (ht n)
  refine ⟨x, hxs, fun x' hx'' ↦ sub_eq_zero.1 (eq_zero_of_forall_mem hM fun n ↦ ?_)⟩
  simpa using sub_mem (hx'' (n + 1)) (hxs (n + 1))

end Reduced

end InfiniteDimFormalGroup.FGA.CartierRing

namespace InfiniteDimFormalGroup.FGA.PTypicalCartierRing

/-- Degenerate case: over the zero ring, `Cart_p(A)` has at most one element. -/
theorem subsingleton_of_subsingleton (A : Type u) [CommRing A] [Subsingleton A] (p : ℕ) :
    Subsingleton (PTypicalCartierRing.{u, v} A p) :=
  ⟨fun _ _ ↦ PTypicalCartierRing.ext (funext fun _ ↦ funext fun _ ↦ Subtype.ext
    (Mor.ext (funext fun _ ↦ MvPowerSeries.ext fun _ ↦ Subsingleton.elim _ _)))⟩

/-- Convention: the product `PQ` of `Cart_p(A)` is `P` after `Q`, `(PQ)γ = P(Qγ)`. -/
theorem mul_app {A : Type u} [CommRing A] {p : ℕ} (P Q : PTypicalCartierRing.{u, v} A p)
    (F : FGA.{u, v} A) (γ : {γ : F.law.Curve // γ.IsPTypical p}) :
    (P * Q).app F γ = P.app F (Q.app F γ) :=
  rfl

end InfiniteDimFormalGroup.FGA.PTypicalCartierRing

namespace InfiniteDimFormalGroup.Curve

/-- `(X + Y)(a, b) = a + b`, the substitution into the additive law. -/
theorem subst₂_gaLaw {R τ : Type*} [CommRing R] (a b : Unit → MvPowerSeries τ R) :
    subst₂ (fun _ ↦ (X (0, ()) + X (1, ()) : MvPowerSeries (Fin 2 × Unit) R)) a b = a + b := by
  funext i
  have e : (X (0, ()) + X (1, ()) : MvPowerSeries (Fin 2 × Unit) R) =
      ((MvPolynomial.X (0, ()) + MvPolynomial.X (1, ()) : MvPolynomial (Fin 2 × Unit) R) :
        MvPowerSeries (Fin 2 × Unit) R) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  simp only [subst₂]
  rw [e, subst_coe]
  simp only [Fin.isValue, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]

/-- The additive formal group law `𝔾̂_a`, `F(X, Y) = X + Y`, over `A`. -/
def gaLaw (A : Type u) [CommRing A] : InfiniteDimFormalGroup A Unit where
  law _ := X (0, ()) + X (1, ())
  modEqDegree_law _ _ _ := rfl
  hasSubst_law := hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  assoc := by simp only [subst₂_gaLaw, add_assoc]

/-- The law of `𝔾̂_a` over `A`, read over an `A`-algebra `B`, is that of `𝔾̂_a` over `B`. -/
theorem map_gaLaw {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    (fun i ↦ MvPowerSeries.map φ ((gaLaw A).law i)) = fun _ ↦ X (0, ()) + X (1, ()) :=
  funext fun _ ↦ by simp [gaLaw, map_X]

/-- The curve `γ(t) = tⁿ` (`n ≥ 1`) of `𝔾̂_a`. -/
def powCurve (A : Type u) [CommRing A] (n : ℕ) (hn : n ≠ 0) : (gaLaw A).Curve :=
  ⟨fun _ ↦ X () ^ n, fun _ ↦ by simp [hn], hasSubst_of_constantCoeff_zero fun _ ↦ by simp [hn]⟩

/-- Non-instance: in the additive law over `ℤ` the curve `t²` is not `3`-typical: at `ℓ = 2`,
`ζ = -1` in `ℤ[x]/(x + 1)` and `t² +_F (ζt)² = 2t² ≠ 0`. -/
theorem not_isPTypical_powCurve_two : ¬ IsPTypical 3 (powCurve ℤ 2 two_ne_zero) := by
  intro h
  have h2 := h 2 Nat.prime_two (by decide)
  dsimp only at h2
  rw [map_gaLaw] at h2
  simp only [show List.range (2 - 1) = [0] from rfl, List.foldr_cons, List.foldr_nil,
    subst₂_gaLaw] at h2
  have hc := congrArg (fun s ↦ coeff (Finsupp.single () 2) (s ())) h2
  simp only [Pi.add_apply, map_add, coeff_rescale] at hc
  simp only [powCurve, map_pow, map_X, coeff_X_pow, if_pos, Finsupp.prod_single_index, pow_zero,
    mul_one] at hc
  rw [Pi.zero_apply, map_zero] at hc
  have hψ := congrArg (AdjoinRoot.lift (RingHom.id ℤ) (-1)
    (by simp [Polynomial.cyclotomic_two])) hc
  simp only [map_add, map_pow, map_one, AdjoinRoot.lift_root, map_zero] at hψ
  norm_num at hψ

/-- Instance: in the additive law over any `A` the curve `t` is `p`-typical for every `p`: for a
prime `ℓ`, `t +_F ζt +_F ⋯ +_F ζ^{ℓ-1}t = Φ_ℓ(ζ)t = 0`. -/
theorem isPTypical_powCurve_one (A : Type u) [CommRing A] (p : ℕ) :
    IsPTypical p (powCurve A 1 one_ne_zero) := by
  intro ℓ hℓ _
  have := Fact.mk hℓ
  dsimp only
  rw [map_gaLaw]
  set B := AdjoinRoot (Polynomial.cyclotomic ℓ A)
  set ζ := AdjoinRoot.root (Polynomial.cyclotomic ℓ A)
  have hg (k : ℕ) : rescale (fun _ ↦ ζ ^ k)
      (MvPowerSeries.map (algebraMap A (AdjoinRoot (Polynomial.cyclotomic ℓ A)))
        (X () ^ 1 : MvPowerSeries Unit A)) = C (ζ ^ k) * X () := by
    refine MvPowerSeries.ext fun n ↦ ?_
    simp only [pow_one, map_X, coeff_rescale, coeff_C_mul, coeff_X]
    split_ifs with h
    · subst h
      simp
    · simp
  have fold (c : ℕ → B) (m : ℕ) : ∀ M : List ℕ,
      M.foldr (fun k σ ↦ subst₂ (fun _ ↦ (X (0, ()) + X (1, ()) :
        MvPowerSeries (Fin 2 × Unit) B)) (fun _ ↦ C (c k) * X ()) σ) (fun _ ↦ C (c m) * X ()) =
        fun _ ↦ C ((M.map c).sum + c m) * X () := by
    intro M
    induction M with
    | nil => simp
    | cons k M ih =>
      rw [List.foldr_cons, ih, subst₂_gaLaw]
      funext _
      simp [add_mul, add_assoc]
  have hsum (n : ℕ) : ((List.range n).map (ζ ^ ·)).sum = ∑ k ∈ Finset.range n, ζ ^ k := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ, List.map_singleton, List.sum_singleton]
  have hζ : ∑ k ∈ Finset.range ℓ, ζ ^ k = 0 := by
    have h := (congrArg ((Polynomial.eval₂ (AdjoinRoot.of _) ζ))
      (Polynomial.cyclotomic_prime A ℓ)).symm.trans (AdjoinRoot.eval₂_root _)
    simpa only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow] using h
  dsimp only [powCurve]
  simp only [hg]
  rw [fold (ζ ^ ·), hsum, ← Finset.sum_range_succ, Nat.sub_add_cancel hℓ.one_le, hζ]
  funext _
  simp

/-- The additive law is commutative. -/
instance (A : Type u) [CommRing A] : (gaLaw A).IsComm :=
  ⟨by simp only [gaLaw, subst₂_gaLaw]; funext _; exact add_comm _ _⟩

/-- `𝔾̂_a` as an object of `FGA`. -/
def gaFGA (A : Type u) [CommRing A] : FGA.{u, 0} A := ⟨Unit, gaLaw A⟩

/-- The `p`-typical curve `γ(t) = t` of `𝔾̂_a`, as an element of `𝒞_p(𝔾̂_a; A)`. -/
def tPTypical (A : Type u) [CommRing A] (p : ℕ) :
    {γ : (gaFGA A).law.Curve // γ.IsPTypical p} :=
  ⟨powCurve A 1 one_ne_zero, isPTypical_powCurve_one A p⟩

end InfiniteDimFormalGroup.Curve

namespace InfiniteDimFormalGroup.FGA.PTypicalCartierRing

open Curve

/-- Non-degenerate case: `Cart_p(ℤ)` is not the zero ring, `1 ≠ 0`, since `1` fixes the `p`-typical
curve `t` of `𝔾̂_a` over `ℤ` and `0` sends it to `0`. -/
theorem one_ne_zero_int (p : ℕ) : (1 : PTypicalCartierRing.{0, 0} ℤ p) ≠ 0 := by
  intro h
  have h1 := congrArg (fun P : PTypicalCartierRing.{0, 0} ℤ p ↦
    coeff (Finsupp.single () 1) ((P.app (gaFGA ℤ) (tPTypical ℤ p)).1.toFun ())) h
  change coeff (Finsupp.single () 1) (X () ^ 1 : MvPowerSeries Unit ℤ) = coeff _ 0 at h1
  rw [pow_one, coeff_X, if_pos rfl, map_zero] at h1
  exact one_ne_zero h1

/-- Instance: the sum of `Cart_p(A)` is the `F`-sum; on `𝔾̂_a`, `(1 + 1)t = t +_F t = 2t`. -/
theorem add_one_one_app_gaFGA (A : Type u) [CommRing A] (p : ℕ) :
    ((1 + 1 : PTypicalCartierRing.{u, 0} A p).app (gaFGA A) (tPTypical A p)).1.toFun () =
      2 * X () := by
  change subst₂ (fun _ ↦ (X (0, ()) + X (1, ()) : MvPowerSeries (Fin 2 × Unit) A))
    (fun _ ↦ X () ^ 1) (fun _ ↦ X () ^ 1) () = _
  rw [subst₂_gaLaw, Pi.add_apply, pow_one, two_mul]

/-- Non-instance: `1 + 1 ≠ 1` in `Cart_p(ℤ)`, since `(1 + 1)t = 2t ≠ t` on `𝔾̂_a` over `ℤ`. -/
theorem one_add_one_ne_one_int (p : ℕ) : (1 + 1 : PTypicalCartierRing.{0, 0} ℤ p) ≠ 1 := by
  intro h
  have h1 := congrArg (fun P : PTypicalCartierRing.{0, 0} ℤ p ↦
    coeff (Finsupp.single () 1) ((P.app (gaFGA ℤ) (tPTypical ℤ p)).1.toFun ())) h
  simp only [add_one_one_app_gaFGA] at h1
  change coeff (Finsupp.single () 1) (2 * X () : MvPowerSeries Unit ℤ) =
    coeff (Finsupp.single () 1) (X () ^ 1 : MvPowerSeries Unit ℤ) at h1
  rw [pow_one, show (2 : MvPowerSeries Unit ℤ) = C 2 from rfl, coeff_C_mul, coeff_X,
    if_pos rfl] at h1
  norm_num at h1

end InfiniteDimFormalGroup.FGA.PTypicalCartierRing

namespace ReducedPTypicalCartierModule

variable (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A]

/-- Degenerate case: the zero group is a reduced `Cart_p(A)`-module, of finite `V`-dimension
(`V`-basis of size `0`). -/
theorem exists_punit_hasFiniteVDimension :
    ∃ R : ReducedPTypicalCartierModule p A PUnit.{w + 1}, R.HasFiniteVDimension := by
  have e : ∀ f g : AddMonoid.End PUnit.{w + 1}, f = g := fun _ _ ↦ AddMonoidHom.ext fun _ ↦ rfl
  exact ⟨{ verschiebung := 0
           frobenius := 0
           homothety := { toFun := fun _ ↦ 0, map_zero' := rfl, map_one' := e _ _,
                          map_mul' := fun _ _ ↦ e _ _ }
           frobenius_verschiebung := e _ _
           homothety_verschiebung := fun _ ↦ e _ _
           frobenius_homothety := fun _ ↦ e _ _
           homothety_add := fun _ _ _ _ ↦ ⟨0, rfl⟩
           verschiebung_injective := fun _ _ _ ↦ rfl
           separated := fun _ _ ↦ rfl
           complete := fun _ _ ↦ ⟨0, fun _ ↦ ⟨0, rfl⟩⟩
           exists_basis := ⟨∅, fun _ ↦ ⟨0, 0, rfl⟩, fun _ _ ↦ Finsupp.ext fun j ↦ False.elim j.2⟩ },
    0, Fin.elim0, fun _ ↦ ⟨fun _ ↦ Fin.elim0, fun _ ↦ ⟨0, rfl⟩,
      fun _ _ ↦ funext fun _ ↦ funext fun i ↦ Fin.elim0 i⟩⟩

/-- Non-instance: an abelian group with `VM = M` is a reduced `Cart_p(A)`-module only if it is
zero (`M = lim M/VⁿM` fails for a nonzero `V`-divisible group). -/
theorem subsingleton_of_surjective {M : Type w} [AddCommGroup M]
    (R : ReducedPTypicalCartierModule p A M) (hV : Function.Surjective R.verschiebung) :
    Subsingleton M :=
  ⟨fun x y ↦ (R.separated x fun n ↦ hV.iterate n x).trans
    (R.separated y fun n ↦ hV.iterate n y).symm⟩

/-- Characterisation: finite `V`-dimension makes `M/VM` finitely spanned through `⟨a⟩`: every `x`
is `Σᵢ ⟨aᵢ⟩eᵢ` modulo `VM` for the `V`-basis `e₁, …, e_h`. -/
theorem exists_fin_span_of_hasFiniteVDimension {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
    {M : Type w} [AddCommGroup M] (R : ReducedPTypicalCartierModule p A M)
    (hR : R.HasFiniteVDimension) :
    ∃ (h : ℕ) (e : Fin h → M), ∀ x, ∃ (a : Fin h → A) (y : M),
      R.verschiebung y = x - ∑ i, R.homothety (a i) (e i) := by
  obtain ⟨h, e, he⟩ := hR
  refine ⟨h, e, fun x ↦ ?_⟩
  obtain ⟨a, ha, -⟩ := he x
  obtain ⟨y, hy⟩ := ha 1
  refine ⟨a 0, y, ?_⟩
  simpa only [pow_one, Finset.sum_range_one, pow_zero, AddMonoid.End.coe_one, id_eq] using hy

end ReducedPTypicalCartierModule

namespace LazardWittModel

open WittVector

variable (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A]

local notation "𝕎" => WittVector p

/-- `z ∈ Vⁿ W(A)` iff the first `n` coefficients of `z` vanish. -/
theorem witt_memV_iff (n : ℕ) (z : 𝕎 A) :
    (∃ y, verschiebung^[n] y = z) ↔ ∀ i < n, z.coeff i = 0 :=
  ⟨fun ⟨y, hy⟩ _ hi ↦ hy ▸ iterate_verschiebung_coeff_eq_zero y hi,
    fun h ↦ ⟨_, (eq_iterate_verschiebung h).symm⟩⟩

/-- `x - y ∈ Vⁿ W(A)` iff `x` and `y` agree in the first `n` coefficients. -/
theorem witt_sub_coeff_eq_zero_iff (n : ℕ) (x y : 𝕎 A) :
    (∀ i < n, (x - y).coeff i = 0) ↔ ∀ i < n, x.coeff i = y.coeff i := by
  rw [← mem_ker_truncate, RingHom.mem_ker, map_sub, sub_eq_zero, TruncatedWittVector.ext_iff]
  simp only [coeff_truncate]
  exact Fin.forall_iff

/-- `s = [s₀] + V(s₁, s₂, …)`. -/
theorem witt_teichmuller_add_verschiebung (s : 𝕎 A) :
    teichmuller p (s.coeff 0) + verschiebung (s.shift 1) = s := by
  ext n
  rw [coeff_add_of_disjoint]
  · cases n with
    | zero => rw [teichmuller_coeff_zero, verschiebung_coeff_zero, add_zero]
    | succ n =>
      rw [teichmuller_coeff_pos p _ _ n.succ_pos, verschiebung_coeff_succ, shift_coeff, zero_add,
        add_comm]
  · intro n
    cases n with
    | zero => exact Or.inr (verschiebung_coeff_zero _)
    | succ n => exact Or.inl (teichmuller_coeff_pos p _ _ n.succ_pos)

/-- `s = Σ_{n < N} Vⁿ[sₙ] + V^N t` for some `t`. -/
theorem witt_exists_eq_sum_add (N : ℕ) : ∀ s : 𝕎 A, ∃ t, s = ∑ n ∈ Finset.range N,
    verschiebung^[n] (teichmuller p (s.coeff n)) + verschiebung^[N] t := by
  induction N with
  | zero => exact fun s ↦ ⟨s, by simp only [Finset.range_zero, Finset.sum_empty,
      Function.iterate_zero_apply, zero_add]⟩
  | succ N ih =>
    intro s
    obtain ⟨t, ht⟩ := ih (s.shift 1)
    refine ⟨t, ?_⟩
    conv_lhs => rw [← witt_teichmuller_add_verschiebung p A s, ht]
    rw [map_add, map_sum, Finset.sum_range_succ', Function.iterate_succ_apply']
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, shift_coeff,
      Nat.add_comm 1]
    abel

variable [CharP A p]

/-- `F[a] = [aᵖ]`. -/
theorem witt_frobenius_teichmuller (a : A) :
    WittVector.frobenius (teichmuller p a) = teichmuller p (a ^ p) := by
  rw [frobenius_eq_map_frobenius, map_teichmuller, frobenius_def]

/-- The homotheties `⟨a⟩ x = [a] x` of `W(A)`. -/
def wittHomothety : A →*₀ AddMonoid.End (𝕎 A) where
  toFun a := AddMonoidHom.mulLeft (teichmuller p a)
  map_zero' := AddMonoidHom.ext fun x ↦ by
    change teichmuller p 0 * x = 0
    rw [teichmuller_zero, zero_mul]
  map_one' := AddMonoidHom.ext fun x ↦ by
    change teichmuller p 1 * x = x
    rw [map_one, one_mul]
  map_mul' a b := AddMonoidHom.ext fun x ↦ by
    change teichmuller p (a * b) * x = teichmuller p a * (teichmuller p b * x)
    rw [map_mul, mul_assoc]

/-- The `p`-typical Witt vectors `W(A)` (`A` of characteristic `p`) with `V` the
Verschiebung, `f` the Frobenius and `⟨a⟩ = [a]·`, Lazard's reduced `Cart_p(A)`-module of `𝔾̂_m`. -/
def wittModel : ReducedPTypicalCartierModule p A (𝕎 A) where
  verschiebung := verschiebung
  frobenius := (WittVector.frobenius : 𝕎 A →+* 𝕎 A).toAddMonoidHom
  homothety := wittHomothety p A
  frobenius_verschiebung := AddMonoidHom.ext fun x ↦ by
    change WittVector.frobenius (verschiebung x) = (p : AddMonoid.End (𝕎 A)) x
    rw [frobenius_verschiebung, AddMonoid.End.natCast_apply, nsmul_eq_mul, mul_comm]
  homothety_verschiebung a := AddMonoidHom.ext fun x ↦ by
    change teichmuller p a * verschiebung x = verschiebung (teichmuller p (a ^ p) * x)
    rw [← witt_frobenius_teichmuller, mul_comm, ← verschiebung_mul_frobenius, mul_comm]
  frobenius_homothety a := AddMonoidHom.ext fun x ↦ by
    change WittVector.frobenius (teichmuller p a * x) =
      teichmuller p (a ^ p) * WittVector.frobenius x
    rw [map_mul, witt_frobenius_teichmuller]
  homothety_add a b x N := by
    obtain ⟨t, ht⟩ := witt_exists_eq_sum_add p A N (teichmuller p a + teichmuller p b)
    refine ⟨t * WittVector.frobenius^[N] x, ?_⟩
    change verschiebung^[N] (t * WittVector.frobenius^[N] x) =
      teichmuller p a * x + teichmuller p b * x - ∑ n ∈ Finset.range N, verschiebung^[n]
        (teichmuller p ((teichmuller p a + teichmuller p b).coeff n) *
          WittVector.frobenius^[n] x)
    rw [← iterate_verschiebung_mul_left]
    simp only [← iterate_verschiebung_mul_left]
    rw [← Finset.sum_mul]
    linear_combination (-x) * ht
  verschiebung_injective := verschiebung_injective p A
  separated x hx := by
    ext n
    obtain ⟨y, hy⟩ := hx (n + 1)
    rw [zero_coeff]
    exact (witt_memV_iff p A (n + 1) x).1 ⟨y, hy⟩ n n.lt_succ_self
  complete s hs := by
    have step (n : ℕ) : ∀ i < n, (s (n + 1)).coeff i = (s n).coeff i := by
      obtain ⟨y, hy⟩ := hs n
      exact (witt_sub_coeff_eq_zero_iff p A n _ _).1 ((witt_memV_iff p A n _).1 ⟨y, hy⟩)
    have stable (n m : ℕ) (hnm : n ≤ m) : ∀ i < n, (s m).coeff i = (s n).coeff i := by
      induction m, hnm using Nat.le_induction with
      | base => exact fun _ _ ↦ rfl
      | succ m hnm ih => exact fun i hi ↦ (step m i (by omega)).trans (ih i hi)
    refine ⟨WittVector.mk p fun i ↦ (s (i + 1)).coeff i, fun n ↦ ?_⟩
    exact (witt_memV_iff p A n _).2 ((witt_sub_coeff_eq_zero_iff p A n _ _).2 fun i hi ↦
      (stable (i + 1) n hi i i.lt_succ_self).symm)
  exists_basis := by
    refine ⟨{1}, fun x ↦ ?_, fun c ⟨y, hy⟩ ↦ ?_⟩
    · refine ⟨Finsupp.single ⟨1, rfl⟩ (x.coeff 0), ?_⟩
      rw [Finsupp.sum_single_index (map_zero (wittHomothety p A) ▸ rfl)]
      obtain ⟨y, hy⟩ := (witt_memV_iff p A 1 (x - wittHomothety p A (x.coeff 0) 1)).2
        ((witt_sub_coeff_eq_zero_iff p A 1 _ _).2 fun i hi ↦ by
          rw [Nat.lt_one_iff.1 hi]
          change x.coeff 0 = (teichmuller p (x.coeff 0) * 1).coeff 0
          rw [mul_one, teichmuller_coeff_zero])
      exact ⟨y, hy⟩
    · rw [Finsupp.unique_single c, Finsupp.sum_single_index (map_zero (wittHomothety p A) ▸ rfl)]
        at hy
      have h0 := (witt_memV_iff p A 1 _).1 ⟨y, hy⟩ 0 one_pos
      have e1 : ((default : ({1} : Set (𝕎 A))) : 𝕎 A) = 1 := rfl
      change (teichmuller p (c default) * ((default : ({1} : Set (𝕎 A))) : 𝕎 A)).coeff 0 = 0
        at h0
      rw [e1, mul_one, teichmuller_coeff_zero] at h0
      rw [Finsupp.unique_single c, h0, Finsupp.single_zero]

end LazardWittModel

namespace ReducedPTypicalCartierModule

open LazardWittModel WittVector

variable (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [CharP A p]

local notation "𝕎" => WittVector p

/-- Instance: the Witt model `W(A)` (`A` of characteristic `p`) has `V`-dimension `1`, with
`V`-basis `{1}`: every `x` is uniquely `Σₙ Vⁿ[aₙ]`, namely with `aₙ = xₙ`. -/
theorem hasFiniteVDimension_wittModel : (wittModel p A).HasFiniteVDimension := by
  have hV (n : ℕ) (z : 𝕎 A) :
      ((wittModel p A).verschiebung ^ n) z = WittVector.verschiebung^[n] z := by
    rw [AddMonoid.End.coe_pow]
    rfl
  have hH (a : A) : (wittModel p A).homothety a 1 = teichmuller p a := mul_one _
  refine ⟨1, fun _ ↦ 1, fun x ↦ ⟨fun n _ ↦ x.coeff n, fun N ↦ ?_, fun a ha ↦ ?_⟩⟩
  · obtain ⟨t, ht⟩ := witt_exists_eq_sum_add p A N x
    refine ⟨t, ?_⟩
    simp only [hV, hH, Finset.univ_unique, Finset.sum_singleton]
    rw [eq_sub_iff_add_eq']
    exact ht.symm
  ·
    have key (b : ℕ → Fin 1 → A) (hb : ∀ N, ∃ y, ((wittModel p A).verschiebung ^ N) y =
        x - ∑ n ∈ Finset.range N, ∑ i, ((wittModel p A).verschiebung ^ n)
          ((wittModel p A).homothety (b n i) ((fun _ ↦ (1 : 𝕎 A)) i))) (n : ℕ) :
        ∃ z, WittVector.verschiebung^[n] z = x - ∑ m ∈ Finset.range n, WittVector.verschiebung^[m]
          (teichmuller p (b m 0)) ∧ z.coeff 0 = b n 0 := by
      obtain ⟨z, hz⟩ := hb n
      obtain ⟨y, hy⟩ := hb (n + 1)
      simp only [hV, hH, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero] at hz hy
      refine ⟨z, hz, ?_⟩
      have e : ((wittModel p A).verschiebung ^ n)
          (z - teichmuller p (b n 0) - WittVector.verschiebung y) = 0 := by
        rw [map_sub, map_sub, hV, hV, hV, hz, ← Function.iterate_succ_apply, hy,
          Finset.sum_range_succ]
        abel
      have inj : Function.Injective ⇑((wittModel p A).verschiebung ^ n) := by
        rw [AddMonoid.End.coe_pow]
        exact (WittVector.verschiebung_injective p A).iterate n
      have e' := inj (e.trans (map_zero _).symm)
      rw [sub_sub, sub_eq_zero] at e'
      rw [e', add_coeff_zero, teichmuller_coeff_zero, verschiebung_coeff_zero, add_zero]
    have ha' : ∀ N, ∃ y, ((wittModel p A).verschiebung ^ N) y =
        x - ∑ n ∈ Finset.range N, ∑ i, ((wittModel p A).verschiebung ^ n)
          ((wittModel p A).homothety ((fun n _ ↦ x.coeff n : ℕ → Fin 1 → A) n i)
            ((fun _ ↦ (1 : 𝕎 A)) i)) := fun N ↦ by
      obtain ⟨t, ht⟩ := witt_exists_eq_sum_add p A N x
      refine ⟨t, ?_⟩
      simp only [hV, hH, Finset.univ_unique, Finset.sum_singleton]
      rw [eq_sub_iff_add_eq']
      exact ht.symm
    have all (n : ℕ) : ∀ m < n + 1, a m 0 = x.coeff m := by
      induction n with
      | zero =>
        intro m hm
        obtain rfl : m = 0 := by omega
        obtain ⟨z, hz, hz0⟩ := key a ha 0
        obtain ⟨z', hz', hz0'⟩ := key _ ha' 0
        simp only [Finset.range_zero, Finset.sum_empty, Function.iterate_zero_apply] at hz hz'
        rw [← hz0, ← hz0', hz, hz']
      | succ n ih =>
        intro m hm
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · exact ih m hm
        obtain ⟨z, hz, hz0⟩ := key a ha (n + 1)
        obtain ⟨z', hz', hz0'⟩ := key _ ha' (n + 1)
        have hs : ∑ m ∈ Finset.range (n + 1), WittVector.verschiebung^[m] (teichmuller p (a m 0)) =
            ∑ m ∈ Finset.range (n + 1), WittVector.verschiebung^[m]
              (teichmuller p ((fun n _ ↦ x.coeff n : ℕ → Fin 1 → A) m 0)) :=
          Finset.sum_congr rfl fun m hm ↦ by rw [ih m (Finset.mem_range.1 hm)]
        rw [hs, ← hz'] at hz
        rw [← hz0, ← hz0', (WittVector.verschiebung_injective p A).iterate (n + 1) hz]
    funext n i
    rw [Subsingleton.elim i 0]
    exact all n n n.lt_succ_self

end ReducedPTypicalCartierModule

namespace MvFormalGroup

variable {k : Type u} [Field k]

/-- Degenerate case: the identity of a zero-dimensional law is an isogeny (rank `0` = dim `0`). -/
theorem isIsogeny_id_of_dim_zero (F : MvFormalGroup k 0) : (Hom.id F).IsIsogeny := by
  refine ⟨rfl, ?_⟩
  have hR : Function.Surjective (Algebra.linearMap k (MvPowerSeries (Fin 0) k)) := fun f ↦
    ⟨constantCoeff f, MvPowerSeries.ext fun d ↦ by
      rw [show d = 0 from Finsupp.ext fun i ↦ i.elim0]
      simp [Algebra.linearMap_apply, MvPowerSeries.algebraMap_apply,
        coeff_zero_eq_constantCoeff_apply]⟩
  have : Module.Finite k (MvPowerSeries (Fin 0) k) := Module.Finite.of_surjective _ hR
  unfold Hom.HasFiniteKernel
  exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ k _).toLinearMap
    (Ideal.Quotient.mkₐ_surjective k _)

/-- Non-instance: a homomorphism between laws of different dimensions is never an isogeny. -/
theorem not_isIsogeny_of_ne {m n : ℕ} {F : MvFormalGroup k m} {G : MvFormalGroup k n}
    (hmn : m ≠ n) (α : Hom F G) : ¬ α.IsIsogeny :=
  fun h ↦ hmn h.1

/-- Test (infinite-height side): a homomorphism `α(X) = 0` out of a law of positive dimension
(e.g. `[p]` of `𝔾̂_a^{m+1}` in characteristic `p`) is not an isogeny: `k[[X_1, …, X_{m+1}]]/(0)`
is infinite-dimensional (its coefficients of `X_1^i` alone map it onto every `k^N`). -/
theorem not_isIsogeny_of_toFun_eq_zero {m n : ℕ} {F : MvFormalGroup k (m + 1)}
    {G : MvFormalGroup k n} (α : Hom F G) (h0 : α.toFun = 0) : ¬ α.IsIsogeny := by
  rintro ⟨-, hfin⟩
  have hI : Ideal.span (Set.range α.toFun) = ⊥ := by
    rw [h0, Ideal.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    rfl
  unfold Hom.HasFiniteKernel at hfin
  rw [hI] at hfin
  let e : (MvPowerSeries (Fin (m + 1)) k ⧸ (⊥ : Ideal (MvPowerSeries (Fin (m + 1)) k))) ≃ₐ[k]
      MvPowerSeries (Fin (m + 1)) k :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.quotientBot _) fun _ ↦ rfl
  have : Module.Finite k (MvPowerSeries (Fin (m + 1)) k) := Module.Finite.equiv e.toLinearEquiv
  let N := Module.finrank k (MvPowerSeries (Fin (m + 1)) k) + 1
  let φ : MvPowerSeries (Fin (m + 1)) k →ₗ[k] (Fin N → k) :=
    { toFun := fun f i ↦ coeff (Finsupp.single 0 (i : ℕ)) f
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hφ : Function.Surjective φ := fun c ↦ by
    refine ⟨fun d ↦ if h : d 0 < N then (if d = Finsupp.single 0 (d 0) then c ⟨d 0, h⟩ else 0)
      else 0, funext fun i ↦ ?_⟩
    change (if h : (Finsupp.single (0 : Fin (m + 1)) (i : ℕ)) 0 < N then
      (if Finsupp.single (0 : Fin (m + 1)) (i : ℕ) = Finsupp.single 0
        ((Finsupp.single (0 : Fin (m + 1)) (i : ℕ)) 0) then c ⟨_, h⟩ else 0) else 0) = c i
    simp [i.2]
  have := LinearMap.finrank_le_finrank_of_surjective (f := φ) hφ
  rw [Module.finrank_fin_fun] at this
  omega

/-- Instance: the identity of a one-dimensional law is an isogeny (`k[[X]]/(X) = k`). -/
theorem isIsogeny_id_of_dim_one (F : MvFormalGroup k 1) : (Hom.id F).IsIsogeny := by
  refine ⟨rfl, ?_⟩
  unfold Hom.HasFiniteKernel
  have hs : Function.Surjective (Algebra.linearMap k
      (MvPowerSeries (Fin 1) k ⧸ Ideal.span (Set.range (Hom.id F).toFun))) := by
    intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨constantCoeff f, ?_⟩
    rw [Algebra.linearMap_apply, ← Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have hX : (X 0 : MvPowerSeries (Fin 1) k) ∈ Ideal.span (Set.range (Hom.id F).toFun) :=
      Ideal.subset_span ⟨0, rfl⟩
    obtain ⟨g, hg⟩ : (X 0 : MvPowerSeries (Fin 1) k) ∣
        algebraMap k (MvPowerSeries (Fin 1) k) (constantCoeff f) - f := by
      rw [X_dvd_iff]
      intro d hd
      have hd0 : d = 0 := Finsupp.ext fun i ↦ by
        rw [Subsingleton.elim i 0, hd, Finsupp.coe_zero, Pi.zero_apply]
      rw [hd0, map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, constantCoeff_C, sub_self]
    rw [hg]
    exact Ideal.mul_mem_right g _ hX
  exact Module.Finite.of_surjective _ hs

/-- Characterisation: an isogeny `G → F` makes `F` isogenous to `G` (either direction counts). -/
theorem isIsogenous_of_isIsogeny_symm {m : ℕ} {F G : MvFormalGroup k m} (β : Hom G F)
    (h : β.IsIsogeny) : F.IsIsogenous G :=
  Relation.ReflTransGen.single (Or.inr ⟨β, h⟩)

/-- Characterisation: ⸢isogenous⸣ is an equivalence relation on `m`-dimensional laws. -/
theorem isIsogenous_equivalence (m : ℕ) : Equivalence (IsIsogenous (k := k) (m := m)) where
  refl _ := Relation.ReflTransGen.refl
  symm {F G} h := by
    unfold IsIsogenous at h ⊢
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih
  trans := Relation.ReflTransGen.trans

/-- The kernel ring of every homomorphism between zero-dimensional laws is `k`. -/
theorem hasFiniteKernel_of_dim_zero {n : ℕ} {F : MvFormalGroup k 0} {G : MvFormalGroup k n}
    (α : Hom F G) : α.HasFiniteKernel := by
  have hR : Function.Surjective (Algebra.linearMap k (MvPowerSeries (Fin 0) k)) := fun f ↦
    ⟨constantCoeff f, MvPowerSeries.ext fun d ↦ by
      rw [show d = 0 from Finsupp.ext fun i ↦ i.elim0, coeff_zero_eq_constantCoeff_apply,
        Algebra.linearMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, constantCoeff_C, coeff_zero_eq_constantCoeff_apply]⟩
  have : Module.Finite k (MvPowerSeries (Fin 0) k) := Module.Finite.of_surjective _ hR
  exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ k _).toLinearMap
    (Ideal.Quotient.mkₐ_surjective k _)

/-- Degenerate case: any two zero-dimensional laws are isogenous (the unique homomorphism
`F → G`, with empty components, is an isogeny, its kernel ring being `k`). -/
theorem isIsogenous_of_dim_zero (F G : MvFormalGroup k 0) : F.IsIsogenous G :=
  Relation.ReflTransGen.single (Or.inl ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0, funext fun i ↦ i.elim0⟩,
    rfl, hasFiniteKernel_of_dim_zero _⟩)

/-- `X ↦ Xᵖ` is an endomorphism of `𝔾̂_a` over a ring of characteristic `p` (Frobenius). -/
def frobeniusAdditive (p : ℕ) [Fact p.Prime] [CharP k p] : Hom (additive k 1) (additive k 1) where
  toFun _ := X 0 ^ p
  constantCoeff_eq_zero _ := by
    rw [map_pow, constantCoeff_X, zero_pow (Fact.out : p.Prime).ne_zero]
  map_add := by
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hs {τ : Type} (a : Fin 1 → MvPowerSeries τ k) (ha : HasSubst a) :
        (X 0 ^ p : MvPowerSeries (Fin 1) k).subst a = a 0 ^ p := by
      rw [← coe_substAlgHom ha, map_pow, coe_substAlgHom, subst_X ha]
    have hX (c : Fin 2) :
        HasSubst (fun j : Fin 1 ↦ (X (c, j) : MvPowerSeries (Fin 2 × Fin 1) k)) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
    have hA : HasSubst (additive k 1).toFun := hasSubst_of_constantCoeff_zero fun _ ↦ by
      simp only [additive, map_add, constantCoeff_X, add_zero]
    have hab : HasSubst (fun q : Fin 2 × Fin 1 ↦ ![fun _ : Fin 1 ↦
        (X (0, 0) : MvPowerSeries (Fin 2 × Fin 1) k) ^ p, fun _ ↦ X (1, 0) ^ p] q.1 q.2) :=
      hasSubst_of_constantCoeff_zero fun q ↦ by
        rcases q with ⟨c, j⟩
        fin_cases c <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val',
          Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, map_pow,
          constantCoeff_X, ne_eq, hp, not_false_eq_true, zero_pow]
    have := charP_of_injective_algebraMap
      (algebraMap k (MvPowerSeries (Fin 2 × Fin 1) k)).injective p
    funext i
    rw [hs _ hA, hs _ (hX 0), hs _ (hX 1)]
    change (X (0, 0) + X (1, 0) : MvPowerSeries (Fin 2 × Fin 1) k) ^ p =
      (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin 1) k).subst
        (fun q : Fin 2 × Fin 1 ↦ ![fun _ : Fin 1 ↦
          (X (0, 0) : MvPowerSeries (Fin 2 × Fin 1) k) ^ p, fun _ ↦ X (1, 0) ^ p] q.1 q.2)
    rw [← coe_substAlgHom hab, map_add, coe_substAlgHom, subst_X hab, subst_X hab, add_pow_char]
    rfl

/-- Test (finite-height side, non-trivial kernel): over a field of characteristic `p` the
Frobenius `X ↦ Xᵖ` of `𝔾̂_a` is an isogeny, with kernel ring `k[[X]]/(Xᵖ)` of dimension `p > 1`
(spanned by `1, X, …, X^{p-1}`), so an isogeny need not be an isomorphism. -/
theorem isIsogeny_frobeniusAdditive (p : ℕ) [Fact p.Prime] [CharP k p] :
    (frobeniusAdditive (k := k) p).IsIsogeny := by
  refine ⟨rfl, ?_⟩
  unfold Hom.HasFiniteKernel
  have hI : Ideal.span (Set.range (frobeniusAdditive (k := k) p).toFun) =
      Ideal.span {(X 0 : MvPowerSeries (Fin 1) k) ^ p} := by
    rw [show (frobeniusAdditive (k := k) p).toFun = fun _ ↦ X 0 ^ p from rfl, Set.range_const]
  rw [hI]
  let φ : (Fin p → k) →ₗ[k] MvPowerSeries (Fin 1) k :=
    Fintype.linearCombination k fun i : Fin p ↦ (X 0 ^ (i : ℕ) : MvPowerSeries (Fin 1) k)
  refine Module.Finite.of_surjective ((Ideal.Quotient.mkₐ k _).toLinearMap ∘ₗ φ) fun q ↦ ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨fun i ↦ coeff (Finsupp.single 0 (i : ℕ)) f, ?_⟩
  change Ideal.Quotient.mk _ (φ _) = Ideal.Quotient.mk _ f
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro m hm
  have hmd : m = Finsupp.single 0 (m 0) := Finsupp.ext fun j ↦ by
    rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
  rw [map_sub, Fintype.linearCombination_apply, map_sum,
    Finset.sum_eq_single (⟨m 0, hm⟩ : Fin p), coeff_smul, coeff_X_pow, if_pos hmd, mul_one,
    ← hmd, sub_self]
  · intro i _ hi
    rw [coeff_smul, coeff_X_pow, if_neg, mul_zero]
    intro h
    have h0 := congrArg (· 0) h
    simp only [Finsupp.single_eq_same] at h0
    exact hi (Fin.ext h0.symm)
  · exact fun h ↦ absurd (Finset.mem_univ _) h

end MvFormalGroup

namespace MvFormalAModule

variable {A : Type u} [CommRing A] {l : Type v} [Field l] [Algebra A l] {m : ℕ}

/-- Characterisation: ⸢isogenous⸣ is an equivalence relation on `m`-dimensional formal
`A`-modules. -/
theorem isIsogenous_equivalence : Equivalence (IsIsogenous (A := A) (l := l) (m := m)) :=
  Relation.EqvGen.is_equivalence _

/-- Characterisation: isogenous formal `A`-modules have isogenous underlying formal group laws
(each generating homomorphism has finite kernel between laws of the same dimension). -/
theorem isIsogenous_law {M N : MvFormalAModule A l m} (h : M.IsIsogenous N) :
    M.law.IsIsogenous N.law := by
  have E := MvFormalGroup.isIsogenous_equivalence (k := l) m
  induction h with
  | rel _ _ h =>
    obtain ⟨α, -, hα⟩ := h
    exact Relation.ReflTransGen.single (Or.inl ⟨α, rfl, hα⟩)
  | refl => exact E.refl _
  | symm _ _ _ ih => exact E.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact E.trans ih₁ ih₂

/-- Degenerate case: any two zero-dimensional formal `A`-modules over `l` are isogenous (the
unique homomorphism, with empty components, is `A`-linear with kernel ring `l`). -/
theorem isIsogenous_of_dim_zero (M N : MvFormalAModule A l 0) : M.IsIsogenous N :=
  Relation.EqvGen.rel _ _ ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0, funext fun i ↦ i.elim0⟩,
    fun _ i ↦ i.elim0, MvFormalGroup.hasFiniteKernel_of_dim_zero _⟩

end MvFormalAModule

namespace GaCartierModel

open MvPowerSeries InfiniteDimFormalGroup CategoryTheory Filter Topology

section Additive

variable {A : Type u} [CommRing A]

/-- Instance: the curves `𝒞(𝔾̂_a; A)` of the additive formal group are a `Cart(A)`-module:
`(P + Q)γ = Pγ + Qγ` and `0γ = 0`. -/
theorem isModule_gaCurve : FGA.CartierRing.IsModule.{u, 0, u} A (GaCurve A) where
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

/-- Instance: the `Cart(ℤ)`-module `𝒞(𝔾̂_a; ℤ)` of curves `γ(t) ∈ tℤ⟦t⟧` of the additive formal
group, a nonzero group (it contains `t`) on which `Cart(ℤ)` acts faithfully enough that
`V_n γ(t) = γ(tⁿ)`.
See more: Hazewinkel, Formal Groups and Applications, Definition (26.1.7).
Catalogue: ht-def-reduced-cartier-module. -/
theorem isModule_gaCurve_int_prepWitness : FGA.CartierRing.IsModule.{0, 0, 0} ℤ (GaCurve ℤ) :=
  isModule_gaCurve

end Additive

section Reduced

variable {A : Type u} [CommRing A]

/-- The neighbourhoods of `α ∈ Mor(I, J)`: each coefficient vector is locally constant. -/
theorem nhds_mor {I J : Type*} (α : Mor A I J) :
    𝓝 α = ⨅ n : I →₀ ℕ, comap (fun β : Mor A I J ↦ fun j ↦ coeff n (β.toFun j))
      (pure fun j ↦ coeff n (α.toFun j)) := by
  change @nhds _ (⨅ n : I →₀ ℕ, TopologicalSpace.induced
    (fun β : Mor A I J ↦ fun j ↦ coeff n (β.toFun j)) ⊥) α = _
  rw [nhds_iInf]
  refine iInf_congr fun n ↦ ?_
  rw [@nhds_induced _ _ ⊥, @nhds_discrete _ ⊥ (@DiscreteTopology.mk (J → A) ⊥ rfl)]

/-- Fixing one coefficient vector is a neighbourhood. -/
theorem mem_nhds_mor {I J : Type*} (α : Mor A I J) (n : I →₀ ℕ) :
    {β : Mor A I J | ∀ j, coeff n (β.toFun j) = coeff n (α.toFun j)} ∈ 𝓝 α := by
  rw [nhds_mor]
  exact mem_iInf_of_mem n ⟨{fun j ↦ coeff n (α.toFun j)}, mem_pure.2 rfl,
    fun β hβ j ↦ congrFun (Set.mem_singleton_iff.1 hβ) j⟩

/-- The evaluation `Q ↦ Q(γ)` of an operator at a curve `γ` of `F`. -/
def evAt (Q : FGA.CartierRing.{u, 0} A) (F : FGA.{u, 0} A) (γ : F.law.Curve) : F.law.Curve :=
  NatTrans.app Q F γ

/-- Evaluation at a curve is continuous on `Cart(A)`. -/
theorem mem_nhds_cart (Q : FGA.CartierRing.{u, 0} A) (F : FGA.{u, 0} A) (γ : F.law.Curve)
    {s : Set F.law.Curve} (hs : s ∈ 𝓝 (evAt Q F γ)) :
    {P : FGA.CartierRing.{u, 0} A | evAt P F γ ∈ s} ∈ 𝓝 Q := by
  have hc : Continuous fun P : FGA.CartierRing.{u, 0} A ↦ evAt P F γ :=
    continuous_iInf_dom (continuous_iInf_dom continuous_induced_dom)
  exact hc.continuousAt.preimage_mem_nhds hs

/-- The `m`-th coefficient of a curve of `𝔾̂_a`. -/
def cf (m : ℕ) : GaCurve A →+ A where
  toFun γ := coeff (Finsupp.single () m) (Mor.toFun γ ())
  map_zero' := map_zero (coeff (Finsupp.single () m) : MvPowerSeries Unit A →ₗ[A] A)
  map_add' x y := by
    change coeff _ (Mor.toFun (x + y : GaCurve A) ()) = _
    rw [gaCurve_add_toFun, map_add]

/-- Unfolding `cf`. -/
theorem cf_apply (m : ℕ) (γ : GaCurve A) :
    cf m γ = coeff (Finsupp.single () m) (Mor.toFun γ ()) := rfl

/-- A curve has no constant term. -/
theorem cf_zero_left (γ : GaCurve A) : cf 0 γ = 0 := by
  rw [cf_apply, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply]
  exact Mor.constantCoeff_eq_zero γ ()

/-- Curves are determined by their coefficients. -/
theorem gaCurve_ext {x y : GaCurve A} (h : ∀ m, cf m x = cf m y) : x = y :=
  Mor.ext (funext fun _ ↦ MvPowerSeries.ext fun e ↦ by
    rw [Finsupp.unique_single e]
    exact h (e default))

/-- The topology of `𝒞(𝔾̂_a; A)`, that of `Mor(1, 1)`: the `t`-adic one. -/
instance : TopologicalSpace (GaCurve A) := inferInstanceAs (TopologicalSpace (Mor A Unit Unit))

/-- Convergence of curves is eventual agreement of each coefficient. -/
theorem tendsto_gaCurve {ι : Type*} {l : Filter ι} {f : ι → GaCurve A} {γ : GaCurve A} :
    Tendsto f l (𝓝 γ) ↔ ∀ m : ℕ, ∀ᶠ x in l, cf m (f x) = cf m γ := by
  have e : 𝓝 γ = ⨅ n : Unit →₀ ℕ, comap (fun β : GaCurve A ↦ fun j : Unit ↦
      coeff n (Mor.toFun β j)) (pure fun j ↦ coeff n (Mor.toFun γ j)) :=
    nhds_mor (A := A) (I := Unit) (J := Unit) γ
  rw [e, tendsto_iInf]
  simp only [tendsto_comap_iff, tendsto_pure, Function.comp_def, funext_iff]
  refine ⟨fun h m ↦ (h (Finsupp.single () m)).mono fun x hx ↦ hx (), fun h e ↦ ?_⟩
  rw [Finsupp.unique_single e]
  exact (h (e default)).mono fun x hx u ↦ by cases u; exact hx

/-- Each coefficient is locally constant. -/
theorem eventually_cf (γ : GaCurve A) (m : ℕ) : ∀ᶠ δ in 𝓝 γ, cf m δ = cf m γ :=
  tendsto_gaCurve.1 tendsto_id m

/-- `𝒞(𝔾̂_a; A)` is a topological group. -/
instance : IsTopologicalAddGroup (GaCurve A) where
  continuous_add := continuous_iff_continuousAt.2 fun p ↦ tendsto_gaCurve.2 fun m ↦ by
    filter_upwards [(continuous_fst.tendsto p).eventually (eventually_cf p.1 m),
      (continuous_snd.tendsto p).eventually (eventually_cf p.2 m)] with q h1 h2
    rw [map_add, map_add, h1, h2]
  continuous_neg := continuous_iff_continuousAt.2 fun p ↦ tendsto_gaCurve.2 fun m ↦ by
    filter_upwards [eventually_cf p m] with q h
    rw [map_neg, map_neg, h]

/-- `𝔾̂_a^ℕ` as an object of `FGA`. -/
def gaNat : FGA.{u, 0} A := ⟨ℕ, addLaw A ℕ⟩

/-- The curve `Γ = (t, t², t³, …)` of `𝔾̂_a^ℕ`. -/
def univCurve : Mor A Unit ℕ where
  toFun i := X () ^ (i + 1)
  constantCoeff_eq_zero i := by simp
  hasSubst := ⟨fun i ↦ by simp, fun d ↦ (Set.finite_singleton (d () - 1)).subset fun i hi ↦ by
    by_contra h
    apply hi
    rw [coeff_X_pow, if_neg]
    rintro rfl
    simp at h⟩

/-- The homomorphism `𝔾̂_a^ℕ → 𝔾̂_a`, `X ↦ Σ cᵢXᵢ`. -/
def linHom (c : ℕ → A) : Hom (addLaw A ℕ) (addLaw A Unit) where
  toFun _ := linSeries c
  constantCoeff_eq_zero _ := constantCoeff_linSeries c
  hasSubst := hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linSeries c
  map_add := Mor.ext (funext fun _ ↦ by
    change (linSeries c).subst (addLaw A ℕ).law = Mor.toFun (Mor.add (addLaw A Unit) _ _) ()
    rw [add_toFun]
    change (linSeries c).subst (addLaw A ℕ).law =
      (linSeries c).subst (Mor.var 0 : Mor A (Fin 2 × ℕ) ℕ).toFun +
        (linSeries c).subst (Mor.var 1 : Mor A (Fin 2 × ℕ) ℕ).toFun
    ext e
    rw [map_add, coeff_subst_linSeries c (addLaw A ℕ).hasSubst_law,
      coeff_subst_linSeries c (Mor.var 0).hasSubst, coeff_subst_linSeries c (Mor.var 1).hasSubst,
      ← finsum_add_distrib (finite_support_mul (Mor.var 0).hasSubst c e)
        (finite_support_mul (Mor.var 1).hasSubst c e)]
    refine finsum_congr fun i ↦ ?_
    change c i * MvPowerSeries.coeff e (X (0, i) + X (1, i)) =
      c i * MvPowerSeries.coeff e (X (0, i)) + c i * MvPowerSeries.coeff e (X (1, i))
    rw [map_add, mul_add])

/-- Every curve of `𝔾̂_a` is the image of `Γ` under a homomorphism `𝔾̂_a^ℕ → 𝔾̂_a`. -/
theorem comp_univCurve (γ : GaCurve A) :
    (Mor.comp (Hom.toMor (linHom fun i ↦ cf (i + 1) γ)) univCurve : Mor A Unit Unit) = γ := by
  refine Mor.ext (funext fun _ ↦ MvPowerSeries.ext fun e ↦ ?_)
  change MvPowerSeries.coeff e ((linSeries fun i ↦ cf (i + 1) γ).subst (univCurve (A := A)).toFun) =
    MvPowerSeries.coeff e (Mor.toFun γ ())
  rw [coeff_subst_linSeries _ (univCurve (A := A)).hasSubst, Finsupp.unique_single e]
  change ∑ᶠ i, cf (i + 1) γ * MvPowerSeries.coeff _ (X () ^ (i + 1) : MvPowerSeries Unit A) =
    cf (e default) γ
  rcases Nat.eq_zero_or_pos (e default) with h | h
  · rw [h, cf_zero_left]
    exact finsum_eq_zero_of_forall_eq_zero fun i ↦ by
      rw [coeff_X_pow, if_neg, mul_zero]
      intro hi
      simpa using congrArg (· ()) hi
  · have h1 : e default - 1 + 1 = e default := by omega
    rw [finsum_eq_single _ (e default - 1), coeff_X_pow, if_pos (by rw [h1]), mul_one, h1]
    intro i hi
    rw [coeff_X_pow, if_neg, mul_zero]
    intro hi'
    apply hi
    have := congrArg (· ()) hi'
    simp only [Finsupp.single_eq_same] at this
    omega

/-- The coefficients of `Q(Γ)`. -/
def wt (Q : FGA.CartierRing.{u, 0} A) (m i : ℕ) : A :=
  coeff (Finsupp.single () m) (Mor.toFun (evAt Q gaNat univCurve) i)

/-- Finitely many coefficients `wt Q m i` are nonzero. -/
theorem finite_wt (Q : FGA.CartierRing.{u, 0} A) (m : ℕ) : {i | wt Q m i ≠ 0}.Finite :=
  (evAt Q gaNat univCurve : Mor A Unit ℕ).hasSubst.coeff_zero _

/-- `coeff_m Q(γ) = Σᵢ γ_{i+1} coeff_m Q(Γ)ᵢ`, by naturality. -/
theorem cf_ev (Q : FGA.CartierRing.{u, 0} A) (γ : GaCurve A) (m : ℕ) :
    cf m (ev Q γ) = ∑ᶠ i, cf (i + 1) γ * wt Q m i := by
  have h := app_comp Q (F := gaNat) (G := ga A) (linHom fun i ↦ cf (i + 1) γ) univCurve
  have h' : ev Q γ = Mor.comp (Hom.toMor (linHom fun i ↦ cf (i + 1) γ))
      (NatTrans.app Q (gaNat (A := A)) univCurve) := by
    conv_lhs => rw [← comp_univCurve γ]
    exact h
  rw [h']
  exact coeff_subst_linSeries (fun i ↦ cf (i + 1) γ)
    (evAt Q gaNat univCurve : Mor A Unit ℕ).hasSubst
    (Finsupp.single () m)

/-- `Cart(A)` acts continuously on `𝒞(𝔾̂_a; A)`. -/
instance : ContinuousSMul (FGA.CartierRing.{u, 0} A) (GaCurve A) where
  continuous_smul := continuous_iff_continuousAt.2 fun ⟨Q₀, γ₀⟩ ↦ tendsto_gaCurve.2 fun m ↦ by
    have hQ : ∀ᶠ Q in 𝓝 Q₀, ∀ i, wt Q m i = wt Q₀ m i :=
      mem_nhds_cart Q₀ gaNat univCurve (mem_nhds_mor _ (Finsupp.single () m))
    have hγ : ∀ᶠ γ in 𝓝 γ₀, ∀ i ∈ {i | wt Q₀ m i ≠ 0}, cf (i + 1) γ = cf (i + 1) γ₀ :=
      (finite_wt Q₀ m).eventually_all.2 fun i _ ↦ eventually_cf γ₀ (i + 1)
    filter_upwards [(continuous_fst.tendsto (Q₀, γ₀)).eventually hQ,
      (continuous_snd.tendsto (Q₀, γ₀)).eventually hγ] with p h1 h2
    change cf m (ev p.1 p.2) = cf m (ev Q₀ γ₀)
    rw [cf_ev, cf_ev]
    refine finsum_congr fun i ↦ ?_
    rw [h1 i]
    by_cases hi : wt Q₀ m i = 0
    · rw [hi, mul_zero, mul_zero]
    · rw [h2 i hi]

/-- The curve `c t`. -/
def lin (c : A) : GaCurve A :=
  mkCurve (fun _ ↦ C c * X ()) fun _ ↦ by simp

/-- The coefficients of `c t`. -/
theorem cf_lin (c : A) (k : ℕ) : cf k (lin c) = if k = 1 then c else 0 := by
  change MvPowerSeries.coeff _ (C c * X () : MvPowerSeries Unit A) = _
  rw [coeff_C_mul, coeff_X]
  by_cases h : k = 1 <;> simp [h]

/-- `0 t = 0`. -/
theorem lin_zero : lin (0 : A) = 0 :=
  gaCurve_ext fun m ↦ by rw [cf_lin, map_zero]; split_ifs <;> rfl

/-- `V_i` on `𝒞(𝔾̂_a; A)`: `coeff_k γ(tⁱ) = coeff_{k/i} γ` if `i ∣ k`, else `0`. -/
theorem cf_verschiebung (i : ℕ+) (x : GaCurve A) (k : ℕ) :
    cf k ((FGA.verschiebungOperator i : FGA.CartierRing.{u, 0} A) • x) =
      if (i : ℕ) ∣ k then cf (k / i) x else 0 :=
  PowerSeries.coeff_subst_X_pow i.ne_zero (Mor.toFun x ()) k

/-- `V_i(ct) = ctⁱ`. -/
theorem cf_verschiebung_lin (i : ℕ+) (c : A) (k : ℕ) :
    cf k ((FGA.verschiebungOperator i : FGA.CartierRing.{u, 0} A) • lin c) =
      if k = (i : ℕ) then c else 0 := by
  rw [cf_verschiebung, cf_lin]
  by_cases hk : k = (i : ℕ)
  · rw [if_pos (hk ▸ dvd_rfl), hk, Nat.div_self i.pos, if_pos rfl, if_pos rfl]
  · rw [if_neg hk]
    split_ifs with h1 h2
    · exact absurd (by rw [← Nat.div_mul_cancel h1, h2, one_mul]) hk
    · rfl
    · rfl

/-- The curve `t`. -/
def tC : GaCurve A := mkCurve (fun _ ↦ X ()) fun _ ↦ constantCoeff_X ()

/-- `⟨a⟩t = at`. -/
theorem homothety_tC (a : A) :
    (FGA.homothetyOperator a : FGA.CartierRing.{u, 0} A) • (tC : GaCurve A) = lin a :=
  Mor.ext (funext fun _ ↦ by
    change (X () : MvPowerSeries Unit A).subst (fun _ ↦ C a * X ()) = C a * X ()
    exact subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ by simp) ())

/-- `⟨a⟩` on the basis `{t}`. -/
theorem homothety_mem (a : A) (j : ({tC} : Set (GaCurve A))) :
    (FGA.homothetyOperator a : FGA.CartierRing.{u, 0} A) • (j : GaCurve A) = lin a := by
  rw [show (j : GaCurve A) = tC from j.2]
  exact homothety_tC a

/-- The `t`-adic subgroups `{γ | γ ≡ 0 mod tⁿ}`. -/
def tFilt (n : ℕ) : AddSubgroup (GaCurve A) where
  carrier := {γ | ∀ k < n, cf k γ = 0}
  add_mem' {x y} hx hy k hk := by rw [map_add, hx k hk, hy k hk, add_zero]
  zero_mem' _ _ := map_zero _
  neg_mem' {x} hx k hk := by rw [map_neg, hx k hk, neg_zero]

/-- Membership in `tFilt n`. -/
theorem mem_tFilt {n : ℕ} {x : GaCurve A} : x ∈ tFilt n ↔ ∀ k < n, cf k x = 0 := Iff.rfl

/-- `tFilt n` is closed. -/
theorem isClosed_tFilt (n : ℕ) : IsClosed (tFilt (A := A) n : Set (GaCurve A)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro γ hγ
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_tFilt, not_forall] at hγ
  obtain ⟨k, hk, hne⟩ := hγ
  filter_upwards [eventually_cf γ k] with δ hδ
  exact fun hmem ↦ hne (hδ ▸ hmem k hk)

/-- Characterisation: `𝒞ⁿ(𝔾̂_a; A)` is the group of curves `γ ≡ 0 mod tⁿ`. -/
theorem mem_vFiltration (n : ℕ) (x : GaCurve A) :
    x ∈ FGA.CartierRing.vFiltration.{u, 0} A (GaCurve A) n ↔ x ∈ tFilt n := by
  constructor
  · refine fun hx ↦ AddSubgroup.topologicalClosure_minimal _ ?_ (isClosed_tFilt n) hx
    refine iSup₂_le fun i hi ↦ ?_
    rintro _ ⟨y, rfl⟩ k hk
    change cf k ((FGA.verschiebungOperator i : FGA.CartierRing.{u, 0} A) • y) = 0
    rw [cf_verschiebung]
    split_ifs with hd
    · rw [Nat.div_eq_of_lt (by omega), cf_zero_left]
    · rfl
  · intro hx
    let s : ℕ → GaCurve A := fun K ↦ ∑ k ∈ Finset.range K,
      (FGA.verschiebungOperator (Nat.succPNat k) : FGA.CartierRing.{u, 0} A) • lin (cf (k + 1) x)
    have hs (K : ℕ) : s K ∈ ⨆ (i : ℕ+) (_ : n ≤ (i : ℕ)), (DistribSMul.toAddMonoidHom (GaCurve A)
        (FGA.verschiebungOperator i : FGA.CartierRing.{u, 0} A)).range := by
      refine AddSubgroup.sum_mem _ fun k _ ↦ ?_
      by_cases hk : n ≤ k + 1
      · exact AddSubgroup.mem_iSup_of_mem (Nat.succPNat k) (AddSubgroup.mem_iSup_of_mem hk
          (AddMonoidHom.mem_range.2 ⟨_, rfl⟩))
      · rw [hx (k + 1) (by omega), lin_zero, smul_zero]
        exact zero_mem _
    have hT : Tendsto s atTop (𝓝 x) :=
      tendsto_gaCurve.2 fun m ↦ eventually_atTop.2 ⟨m, fun K hK ↦ by
        simp only [s, map_sum, cf_verschiebung_lin]
        rcases m with _ | j
        · rw [cf_zero_left]
          exact Finset.sum_eq_zero fun k _ ↦ if_neg (by rw [Nat.succPNat_coe]; omega)
        · rw [Finset.sum_eq_single j (fun b _ hb ↦ if_neg (by rw [Nat.succPNat_coe]; omega))
            (fun hj ↦ absurd (Finset.mem_range.2 (by omega)) hj),
            if_pos (by rw [Nat.succPNat_coe])]⟩
    show x ∈ (⨆ (i : ℕ+) (_ : n ≤ (i : ℕ)), (DistribSMul.toAddMonoidHom (GaCurve A)
        (FGA.verschiebungOperator i : FGA.CartierRing.{u, 0} A)).range).topologicalClosure
    rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe]
    exact mem_closure_of_tendsto hT (Eventually.of_forall hs)

/-- (ii): the `𝒞ⁿ` are a basis of neighbourhoods of `0` for the `t`-adic topology. -/
theorem hasBasis_gaCurve : (𝓝 (0 : GaCurve A)).HasBasis (fun _ ↦ True)
    fun n ↦ (FGA.CartierRing.vFiltration.{u, 0} A (GaCurve A) n : Set (GaCurve A)) := by
  have e : 𝓝 (0 : GaCurve A) = ⨅ n, 𝓟 (tFilt (A := A) n : Set (GaCurve A)) := by
    refine le_antisymm (le_iInf fun n ↦ le_principal_iff.2 ?_) ?_
    · have := (Set.finite_lt_nat n).eventually_all.2 fun k _ ↦ eventually_cf (0 : GaCurve A) k
      filter_upwards [this] with δ hδ k hk
      rw [hδ k hk, map_zero]
    · exact tendsto_id'.1 (tendsto_gaCurve.2 fun m ↦ mem_iInf_of_mem (m + 1)
        (mem_principal.2 fun δ hδ ↦ by
          change cf m δ = cf m 0
          rw [hδ m m.lt_succ_self, map_zero]))
  have hv : (fun n ↦ (FGA.CartierRing.vFiltration.{u, 0} A (GaCurve A) n : Set (GaCurve A))) =
      fun n ↦ (tFilt (A := A) n : Set (GaCurve A)) :=
    funext fun n ↦ Set.ext (mem_vFiltration n)
  rw [hv, e]
  exact hasBasis_iInf_principal (Antitone.directed_ge fun a b hab δ hδ k hk ↦
    hδ k (lt_of_lt_of_le hk hab))

/-- The zero operator has zero coefficients on `Γ`. -/
theorem wt_zero (m i : ℕ) : wt (0 : FGA.CartierRing.{u, 0} A) m i = 0 :=
  map_zero (MvPowerSeries.coeff (Finsupp.single () m) : MvPowerSeries Unit A →ₗ[A] A)

/-- The curve with coefficients `a`. -/
def ofCoeffs (a : ℕ → A) (h : a 0 = 0) : GaCurve A :=
  mkCurve (fun _ ↦ (fun e ↦ a (e ()) : MvPowerSeries Unit A)) fun _ ↦ by
    change a ((0 : Unit →₀ ℕ) ()) = 0
    exact h

/-- The coefficients of `ofCoeffs a`. -/
theorem cf_ofCoeffs (a : ℕ → A) (h : a 0 = 0) (m : ℕ) : cf m (ofCoeffs a h) = a m := by
  change a ((Finsupp.single () m) ()) = a m
  rw [Finsupp.single_eq_same]

/-- (i): `Σ xᵢyᵢ` converges when `xᵢ → 0` (uniformly, through `Q(Γ)`). -/
theorem summable_gaCurve {ι : Type*} (x : ι → FGA.CartierRing.{u, 0} A) (y : ι → GaCurve A)
    (hx : Tendsto x cofinite (𝓝 0)) : Summable fun i ↦ x i • y i := by
  have hfin (m : ℕ) : (Function.support fun i ↦ cf m (x i • y i)).Finite := by
    have h0 : ∀ᶠ i in cofinite, ∀ j, wt (x i) m j = wt 0 m j :=
      hx.eventually (mem_nhds_cart 0 gaNat univCurve (mem_nhds_mor _ (Finsupp.single () m)))
    refine (Filter.eventually_cofinite.1 h0).subset fun i hi hall ↦ hi ?_
    change cf m (ev (x i) (y i)) = 0
    rw [cf_ev]
    exact finsum_eq_zero_of_forall_eq_zero fun j ↦ by rw [hall j, wt_zero, mul_zero]
  refine ⟨ofCoeffs (fun m ↦ ∑ᶠ i, cf m (x i • y i))
    (finsum_eq_zero_of_forall_eq_zero fun i ↦ cf_zero_left _), ?_⟩
  change Tendsto (fun S : Finset ι ↦ ∑ i ∈ S, x i • y i) atTop (𝓝 _)
  refine tendsto_gaCurve.2 fun m ↦ eventually_atTop.2 ⟨(hfin m).toFinset, fun S hS ↦ ?_⟩
  rw [map_sum, cf_ofCoeffs, finsum_eq_sum_of_support_subset _
    (fun i hi ↦ hS ((hfin m).mem_toFinset.2 hi))]

/-- Instance: the curves `𝒞(𝔾̂_a; A)` with the `t`-adic topology are a reduced `Cart(A)`-module:
`𝒞ⁿ = tⁿA⟦t⟧ ∩ 𝒞`, and `𝒞/𝒞² ≅ A` is free on the class of `t`. -/
theorem isReduced_gaCurve : FGA.CartierRing.IsReduced.{u, 0, u} A (GaCurve A) where
  toIsModule := isModule_gaCurve
  summable := summable_gaCurve
  hasBasis := hasBasis_gaCurve
  verschiebung_smul_mem_iff m x := by
    rw [mem_vFiltration, mem_vFiltration, mem_tFilt, mem_tFilt]
    have hm := m.pos
    constructor
    · intro h k hk
      rcases Nat.lt_succ_iff.1 hk |>.lt_or_eq with hk | rfl
      · rw [Nat.lt_one_iff.1 hk, cf_zero_left]
      · have := h m (by omega)
        rwa [cf_verschiebung, if_pos dvd_rfl, Nat.div_self hm] at this
    · intro h k hk
      rw [cf_verschiebung]
      split_ifs
      · exact h _ ((Nat.div_lt_iff_lt_mul hm).2 (by omega))
      · rfl
  exists_verschiebung_smul_sub_mem m y hy := by
    refine ⟨lin (cf m y), ?_⟩
    rw [mem_vFiltration, mem_tFilt] at hy ⊢
    intro k hk
    rw [map_sub, cf_verschiebung_lin]
    by_cases hkm : k = (m : ℕ)
    · rw [if_pos hkm, hkm, sub_self]
    · rw [if_neg hkm, hy k (by omega), sub_self]
  exists_basis := by
    refine ⟨{tC}, fun x ↦ ⟨Finsupp.single ⟨tC, rfl⟩ (cf 1 x), ?_⟩, fun c hc ↦ ?_⟩
    · rw [Finsupp.sum_single_index (by rw [homothety_mem, lin_zero]), homothety_mem,
        mem_vFiltration, mem_tFilt]
      intro k hk
      rw [map_sub, cf_lin]
      interval_cases k
      · rw [cf_zero_left, if_neg zero_ne_one, sub_zero]
      · rw [if_pos rfl, sub_self]
    · rw [Finsupp.unique_single c, Finsupp.sum_single_index (by rw [homothety_mem, lin_zero]),
        homothety_mem, mem_vFiltration, mem_tFilt] at hc
      have h1 := hc 1 one_lt_two
      rw [cf_lin, if_pos rfl] at h1
      rw [Finsupp.unique_single c, h1, Finsupp.single_zero]

/-- Instance: the reduced `Cart(ℤ)`-module `𝒞(𝔾̂_a; ℤ)` of curves `γ(t) ∈ tℤ⟦t⟧`, `t`-adic
topology, `V_n γ(t) = γ(tⁿ)`, `𝒞/𝒞² ≅ ℤ` free of rank one on the class of `t` (the Cartier
module of `𝔾̂_a`; not the zero module).
See more: Hazewinkel, Formal Groups and Applications, Definition (26.1.7).
Catalogue: ht-def-reduced-cartier-module. -/
theorem isReduced_gaCurve_int_prepWitness : FGA.CartierRing.IsReduced.{0, 0, 0} ℤ (GaCurve ℤ) :=
  isReduced_gaCurve

/-- Non-instance: `𝒞¹ ≠ 𝒞²` on the curves of `𝔾̂_a` over `ℤ`: `t ∈ 𝒞¹` (`𝒞¹ = 𝒞`) but
`t ∉ 𝒞² = t²ℤ⟦t⟧ ∩ 𝒞`. Catches a filtration that forgets the bound `i ≥ n` (then every `𝒞ⁿ` is the
closure of `Σᵢ Vᵢ𝒞 = 𝒞`, and the filtration is constant).
Catalogue: ht-def-reduced-cartier-module. -/
theorem vFiltration_one_ne_two_gaCurve_int :
    FGA.CartierRing.vFiltration.{0, 0} ℤ (GaCurve ℤ) 1 ≠
      FGA.CartierRing.vFiltration.{0, 0} ℤ (GaCurve ℤ) 2 := by
  intro h
  have h1 : (tC : GaCurve ℤ) ∈ FGA.CartierRing.vFiltration.{0, 0} ℤ (GaCurve ℤ) 1 :=
    (mem_vFiltration 1 tC).2 fun k hk ↦ by rw [Nat.lt_one_iff.1 hk, cf_zero_left]
  rw [h, mem_vFiltration, mem_tFilt] at h1
  have h2 := h1 1 one_lt_two
  change MvPowerSeries.coeff (Finsupp.single () 1) (X () : MvPowerSeries Unit ℤ) = 0 at h2
  rw [coeff_X, if_pos rfl] at h2
  exact one_ne_zero h2

end Reduced

end GaCartierModel

namespace GaCartierModel

/-- Instance: the element `1 + 1 = [2]` of `Cart_2(ℤ)`, `γ ↦ γ +_F γ` on the `2`-typical curves of
every `F`; neither `0` nor `1` (on `𝔾̂_a` it sends `t` to `2t`: `add_one_one_app_gaFGA`,
`one_add_one_ne_one_int`).
See more: Hazewinkel, Formal Groups and Applications, (27.7.9).
Catalogue: ht-def-the-ring-cart-p-a. -/
def oneAddOneTwo_prepWitness : InfiniteDimFormalGroup.FGA.PTypicalCartierRing.{0, 0} ℤ 2 :=
  1 + 1

end GaCartierModel

namespace InfiniteDimFormalGroup.Curve

/-- Instance: in the additive law over `ℤ` the curve `t²` is `2`-typical: for an odd prime `ℓ`,
`Σ_{k<ℓ} (ζᵏt)² = (Σ_{k<ℓ} ζ^{2k}) t² = 0`, as `k ↦ 2k mod ℓ` permutes `{0, …, ℓ - 1}`. -/
theorem isPTypical_two_powCurve_two : IsPTypical 2 (powCurve ℤ 2 two_ne_zero) := by
  intro ℓ hℓ hne
  have := Fact.mk hℓ
  dsimp only
  rw [map_gaLaw]
  set B := AdjoinRoot (Polynomial.cyclotomic ℓ ℤ)
  set ζ := AdjoinRoot.root (Polynomial.cyclotomic ℓ ℤ)
  have hg (k : ℕ) : rescale (fun _ ↦ ζ ^ k)
      (MvPowerSeries.map (algebraMap ℤ (AdjoinRoot (Polynomial.cyclotomic ℓ ℤ)))
        (X () ^ 2 : MvPowerSeries Unit ℤ)) = C ((ζ ^ k) ^ 2) * X () ^ 2 := by
    have h1 : rescale (fun _ ↦ ζ ^ k) (X () : MvPowerSeries Unit B) = C (ζ ^ k) * X () := by
      refine MvPowerSeries.ext fun n ↦ ?_
      simp only [coeff_rescale, coeff_C_mul, coeff_X]
      split_ifs with h
      · subst h
        simp
      · simp
    simp only [map_pow, map_X, h1, mul_pow]
  have fold (c : ℕ → B) (m : ℕ) : ∀ M : List ℕ,
      M.foldr (fun k σ ↦ subst₂ (fun _ ↦ (X (0, ()) + X (1, ()) :
        MvPowerSeries (Fin 2 × Unit) B)) (fun _ ↦ C (c k) * X () ^ 2) σ)
          (fun _ ↦ C (c m) * X () ^ 2) = fun _ ↦ C ((M.map c).sum + c m) * X () ^ 2 := by
    intro M
    induction M with
    | nil => simp
    | cons k M ih =>
      rw [List.foldr_cons, ih, subst₂_gaLaw]
      funext _
      simp [add_mul, add_assoc]
  have hsum (c : ℕ → B) (n : ℕ) :
      ((List.range n).map c).sum = ∑ k ∈ Finset.range n, c k := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ, List.map_singleton, List.sum_singleton]
  have hζ : ∑ k ∈ Finset.range ℓ, ζ ^ k = 0 := by
    have h := (congrArg ((Polynomial.eval₂ (AdjoinRoot.of _) ζ))
      (Polynomial.cyclotomic_prime ℤ ℓ)).symm.trans (AdjoinRoot.eval₂_root _)
    simpa only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow] using h
  have hζℓ : ζ ^ ℓ = 1 := by
    have h := congrArg (Polynomial.eval₂ (AdjoinRoot.of _) ζ)
      (Polynomial.cyclotomic_prime_mul_X_sub_one ℤ ℓ)
    rw [Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul, Polynomial.eval₂_sub,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
    exact sub_eq_zero.1 h.symm
  have hpow (n : ℕ) : ζ ^ n = ζ ^ (n % ℓ) := by
    conv_lhs => rw [← Nat.div_add_mod n ℓ, pow_add, pow_mul, hζℓ, one_pow, one_mul]
  have hcop : Nat.Coprime ℓ 2 := (Nat.coprime_primes hℓ Nat.prime_two).2 hne
  have hinj : Set.InjOn (fun k ↦ 2 * k % ℓ) (Finset.range ℓ : Set ℕ) := by
    intro a ha b hb hab
    have h := Nat.ModEq.cancel_left_of_coprime hcop hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  have himage : (Finset.range ℓ).image (fun k ↦ 2 * k % ℓ) = Finset.range ℓ :=
    Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_range.2 (Nat.mod_lt _ hℓ.pos))
      (by rw [Finset.card_image_of_injOn hinj])
  have hsq : ∑ k ∈ Finset.range ℓ, (ζ ^ k) ^ 2 = 0 := by
    calc ∑ k ∈ Finset.range ℓ, (ζ ^ k) ^ 2 = ∑ k ∈ Finset.range ℓ, ζ ^ (2 * k % ℓ) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul, mul_comm, hpow]
      _ = ∑ j ∈ (Finset.range ℓ).image (fun k ↦ 2 * k % ℓ), ζ ^ j :=
          (Finset.sum_image hinj).symm
      _ = 0 := by rw [himage, hζ]
  dsimp only [powCurve]
  simp only [hg]
  rw [fold (fun k ↦ (ζ ^ k) ^ 2), hsum, ← Finset.sum_range_succ, Nat.sub_add_cancel hℓ.one_le,
    hsq]
  funext _
  simp

/-- Non-instance: `p`-typicality depends on `p`: the curve `t²` of `𝔾̂_a` over `ℤ` is `2`-typical
but not `3`-typical. Catches a definition imposing `f_ℓ γ = 0` at every prime `ℓ` (the exclusion
`ℓ ≠ p` dropped), under which `IsPTypical p` no longer depends on `p`.
Catalogue: ht-def-the-ring-cart-p-a. -/
theorem isPTypical_two_ne_three_powCurve_two :
    IsPTypical 2 (powCurve ℤ 2 two_ne_zero) ≠ IsPTypical 3 (powCurve ℤ 2 two_ne_zero) :=
  fun h ↦ not_isPTypical_powCurve_two (h ▸ isPTypical_two_powCurve_two)

end InfiniteDimFormalGroup.Curve

