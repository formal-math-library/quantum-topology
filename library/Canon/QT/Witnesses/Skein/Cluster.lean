import Canon.Skein.Cluster
import Canon.Skein.Cluster.Sanity
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.OreLocalization.Ring

noncomputable section

open LinearMap.BilinForm ClusterAlgebra Matrix Polynomial OreLocalization

namespace QT.Witnesses.Skein.Cluster

section Torus

variable {R L : Type*} [CommRing R] [AddCommGroup L] (ω : Rˣ) (β : LinearMap.BilinForm ℤ L)

/-- `Z_a Z_b = ω^{β(a,b)} Z_{a+b}`. -/
theorem monomial_mul (a b : L) :
    QuantumTorus.monomial R ω β a * QuantumTorus.monomial R ω β b =
      algebraMap R _ ↑(ω ^ β a b) * QuantumTorus.monomial R ω β (a + b) := by
  simp only [QuantumTorus.monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

/-- `Z_0 = 1`. -/
theorem monomial_zero : QuantumTorus.monomial R ω β 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- The preferred basis is `a ↦ Z_a`. -/
theorem basis_apply (a : L) : QuantumTorus.basis ω β a = QuantumTorus.monomial R ω β a := by
  rw [QuantumTorus.basis, Module.Basis.coe_mk]

/-- An element commuting with every `Z_a` is central. -/
theorem mem_center_of_commute (z : QuantumTorus R ω β)
    (h : ∀ a, QuantumTorus.monomial R ω β a * z = z * QuantumTorus.monomial R ω β a) :
    z ∈ Subalgebra.center R (QuantumTorus R ω β) := by
  rw [Subalgebra.mem_center_iff]
  intro x
  have hx := (QuantumTorus.basis ω β).mem_span x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    rw [basis_apply]; exact h a
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul r x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

/-- For `ω³ = 1` the monomial `Z_{3a}` is central. -/
theorem monomial_three_mem_center (h3 : ω ^ 3 = 1) (a : L) :
    QuantumTorus.monomial R ω β (3 • a) ∈ Subalgebra.center R (QuantumTorus R ω β) := by
  refine mem_center_of_commute ω β _ fun c => ?_
  have hp : ∀ m : ℤ, ω ^ (3 * m) = 1 := fun m => by
    rw [zpow_mul, zpow_ofNat, h3, one_zpow]
  rw [monomial_mul, monomial_mul, add_comm c]
  simp only [map_nsmul, LinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, hp]

end Torus

section Domain

variable {L : Type*} [AddCommGroup L] (q : ℂˣ) (β : LinearMap.BilinForm ℤ L)

/-- The coordinate of `(c Z_k)(d Z_l)` at `n`. -/
theorem repr_smul_mul_smul [DecidableEq L] (c d : ℂ) (k l n : L) :
    (QuantumTorus.basis q β).repr ((c • QuantumTorus.basis q β k) *
      (d • QuantumTorus.basis q β l)) n =
        if k + l = n then c * d * ↑(q ^ β k l) else 0 := by
  rw [smul_mul_smul_comm, basis_apply, basis_apply, monomial_mul, ← Algebra.smul_def, smul_smul,
    ← basis_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- The coordinate of `x y` at `n` in the basis `{Z_a}`. -/
theorem repr_mul [DecidableEq L] (x y : QuantumTorus ℂ q β) (n : L) :
    (QuantumTorus.basis q β).repr (x * y) n =
      ∑ k ∈ ((QuantumTorus.basis q β).repr x).support,
        ∑ l ∈ ((QuantumTorus.basis q β).repr y).support,
          if k + l = n then (QuantumTorus.basis q β).repr x k *
            (QuantumTorus.basis q β).repr y l * ↑(q ^ β k l) else 0 := by
  conv_lhs => rw [← (QuantumTorus.basis q β).linearCombination_repr x,
    ← (QuantumTorus.basis q β).linearCombination_repr y]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
    map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, repr_smul_mul_smul]
  exact Finset.sum_comm

/-- The quantum torus over `ℂ` of a lattice with unique sums has no zero divisors. -/
theorem noZeroDivisors [UniqueSums L] : NoZeroDivisors (QuantumTorus ℂ q β) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    classical
    set b := QuantumTorus.basis q β
    by_contra hxy
    push_neg at hxy
    have hA : (b.repr x).support.Nonempty :=
      Finsupp.support_nonempty_iff.2 ((b.repr.map_ne_zero_iff).2 hxy.1)
    have hB : (b.repr y).support.Nonempty :=
      Finsupp.support_nonempty_iff.2 ((b.repr.map_ne_zero_iff).2 hxy.2)
    obtain ⟨a₀, ha₀, b₀, hb₀, hu⟩ := UniqueSums.uniqueAdd_of_nonempty hA hB
    have hc := repr_mul q β x y (a₀ + b₀)
    rw [h, map_zero, Finsupp.zero_apply, Finset.sum_eq_single a₀, Finset.sum_eq_single b₀,
      if_pos rfl] at hc
    · exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.1 ha₀)
        (Finsupp.mem_support_iff.1 hb₀)) (Units.ne_zero _) hc.symm
    · intro l hl hne
      rw [if_neg fun he => hne (hu ha₀ hl he).2]
    · exact fun h' => absurd hb₀ h'
    · intro k hk hne
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [if_neg fun he => hne (hu hk hl he).1]
    · exact fun h' => absurd ha₀ h'

/-- The quantum torus is nontrivial: `Z_0 = 1 ≠ 0`. -/
theorem nontrivial : Nontrivial (QuantumTorus ℂ q β) :=
  nontrivial_of_ne 1 0 (by
    rw [← monomial_zero q β, ← basis_apply]; exact (QuantumTorus.basis q β).ne_zero 0)

end Domain

section Ore

variable {J : Type*} [Fintype J] [DecidableEq J] (q : ℂˣ) (β : LinearMap.BilinForm ℤ (J → ℤ))

/-- The central monomial `Z_{3a}` as an element of the centre. -/
def centralMonomial (h3 : q ^ 3 = 1) (a : J → ℤ) : Subring.center (QuantumTorus ℂ q β) :=
  ⟨QuantumTorus.monomial ℂ q β (3 • a), Subring.mem_center_iff.2 fun g =>
    (Subalgebra.mem_center_iff.1 (monomial_three_mem_center q β h3 a) g)⟩

/-- For `q³ = 1`, `T_q(β)` is spanned over its centre by the `Z_r`, `0 ≤ r_i < 3`. -/
theorem finite_center (h3 : q ^ 3 = 1) :
    Module.Finite (Subring.center (QuantumTorus ℂ q β)) (QuantumTorus ℂ q β) := by
  classical
  let T := QuantumTorus ℂ q β
  let rep : (J → Fin 3) → T := fun r => QuantumTorus.monomial ℂ q β fun i => (r i : ℤ)
  refine ⟨⟨Finset.univ.image rep, Submodule.eq_top_iff'.2 fun x => ?_⟩⟩
  have hx := (QuantumTorus.basis q β).mem_span x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    let m : J → ℤ := fun i => c i / 3
    let r : J → Fin 3 := fun i => ⟨(c i % 3).toNat, by omega⟩
    have hc : c = 3 • m + fun i => (r i : ℤ) := by
      funext i
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      simp only [m, r, Fin.val_mk, Nat.cast_ofNat]
      omega
    have he : QuantumTorus.basis q β c = centralMonomial q β h3 m • rep r := by
      rw [basis_apply, Subring.smul_def, smul_eq_mul]
      show _ = QuantumTorus.monomial ℂ q β (3 • m) *
        QuantumTorus.monomial ℂ q β fun i => (r i : ℤ)
      have hp : q ^ β (3 • m) (fun i => (r i : ℤ)) = 1 := by
        rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, zpow_mul, zpow_ofNat,
          h3, one_zpow]
      rw [monomial_mul, hp, Units.val_one, map_one, one_mul, ← hc]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have : a • x = (⟨algebraMap ℂ T a, Subring.mem_center_iff.2 fun g =>
        (Algebra.commutes a g).symm⟩ : Subring.center T) • x := by
      rw [Subring.smul_def, Algebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

/-- For `q³ = 1` every nonzero `s` has a nonzero central multiple `t s = c`. -/
theorem exists_mul_eq_central [UniqueSums (J → ℤ)] (h3 : q ^ 3 = 1)
    (s : QuantumTorus ℂ q β) (hs : s ≠ 0) :
    ∃ (t : QuantumTorus ℂ q β) (c : Subring.center (QuantumTorus ℂ q β)),
      (c : QuantumTorus ℂ q β) ≠ 0 ∧ t * s = c := by
  classical
  haveI := noZeroDivisors q β
  haveI := nontrivial q β
  haveI := finite_center q β h3
  let Z := Subring.center (QuantumTorus ℂ q β)
  have hex : ∃ n, ∃ p : Z[X], p.Monic ∧ p.natDegree = n ∧ aeval s p = 0 := by
    obtain ⟨p, hp, h⟩ := LinearMap.exists_monic_and_aeval_eq_zero Z (Algebra.lmul Z _ s)
    refine ⟨_, p, hp, rfl, ?_⟩
    have := congrArg (fun f => f 1) h
    simp only [aeval_algHom_apply, LinearMap.zero_apply] at this
    simpa using this
  obtain ⟨p, hp, hdeg, hps⟩ := Nat.find_spec hex
  have h0 : p.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨p', hpp'⟩ := X_dvd_iff.2 h0
    have hp' : p'.Monic := monic_X.of_mul_monic_left (hpp' ▸ hp)
    have hs' : aeval s p' = 0 := by
      rw [hpp', map_mul, aeval_X] at hps
      exact (mul_eq_zero.1 hps).resolve_left hs
    have hlt : p'.natDegree < Nat.find hex := by
      rw [← hdeg, hpp', monic_X.natDegree_mul hp', natDegree_X]; omega
    exact Nat.find_min hex hlt ⟨p', hp', rfl, hs'⟩
  refine ⟨aeval s p.divX, -p.coeff 0, ?_, ?_⟩
  · rw [Subring.coe_neg, neg_ne_zero]
    exact fun h => h0 (Subtype.ext h)
  · have h2 := congrArg (aeval s) (divX_mul_X_add p)
    rw [hps, map_add, map_mul, aeval_X, aeval_C] at h2
    rw [Subring.coe_neg]
    exact eq_neg_of_add_eq_zero_left h2

/-- The Ore condition for the nonzero divisors of `T_q(β)`, `q³ = 1`. -/
theorem nonempty_oreSet [UniqueSums (J → ℤ)] (h3 : q ^ 3 = 1) :
    haveI := noZeroDivisors q β
    Nonempty (OreLocalization.OreSet (nonZeroDivisors (QuantumTorus ℂ q β))) := by
  haveI := noZeroDivisors q β
  haveI := nontrivial q β
  refine OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.2 fun r s => ?_
  obtain ⟨t, c, hc, hts⟩ := exists_mul_eq_central q β h3 s (nonZeroDivisors.coe_ne_zero s)
  refine ⟨r * t, ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩, ?_⟩
  rw [mul_assoc, hts]
  exact (Subring.mem_center_iff.1 c.2 r).symm

end Ore

section Triangle

/-- The three corner arcs of the triangle, all (`ex = ∅`). -/
abbrev Ix : Type := Empty ⊕ Fin 3

/-- Labels `Ix → Fin 3`. -/
def idx : Ix → Fin 3 := Sum.elim Empty.elim id

/-- `Λ^∆` of the triangle: `[[0, 1, −1], [−1, 0, 1], [1, −1, 0]]`. -/
def Λtri : Matrix Ix Ix ℤ := of fun i j => !![0, 1, -1; -1, 0, 1; 1, -1, 0] (idx i) (idx j)

/-- `Λ^∆` is skew-symmetric. -/
theorem Λtri_transpose : Λtriᵀ = -Λtri := by
  ext (_ | i) (_ | j)
  · contradiction
  · contradiction
  · contradiction
  · fin_cases i <;> fin_cases j <;> rfl

/-- `β = ⟨·, ·⟩_{Λ^∆}` on `ℤ^∆`. -/
irreducible_def βtri : LinearMap.BilinForm ℤ (Ix → ℤ) := Matrix.toBilin' Λtri

/-- `β(a, a) = 0`. -/
theorem βtri_self (a : Ix → ℤ) : βtri a a = 0 := by
  have h : βtri a a = -βtri a a := by
    rw [βtri_def, Matrix.toBilin'_apply']
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, Λtri_transpose, neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  omega

/-- `q = A^{1/2} = e^{2πi/3}`. -/
irreducible_def q₃ : ℂˣ := ClusterSanity.zeta3

/-- `q³ = 1`. -/
theorem q₃_pow : q₃ ^ 3 = 1 := by
  rw [q₃_def, ← ClusterSanity.orderOf_zeta3]; exact pow_orderOf_eq_one _

/-- The quantum torus `T_q(Λ^∆)`. -/
abbrev Tq : Type := QuantumTorus ℂ q₃ βtri

instance : NoZeroDivisors (QuantumTorus ℂ q₃ βtri) := noZeroDivisors q₃ βtri

instance : Nontrivial (QuantumTorus ℂ q₃ βtri) := nontrivial q₃ βtri

instance oreSetTq : OreLocalization.OreSet (nonZeroDivisors (QuantumTorus ℂ q₃ βtri)) :=
  Classical.choice (nonempty_oreSet q₃ βtri q₃_pow)

/-- `F`: the skew field of fractions of `T_q(Λ^∆)`, the Ore localization at `T⁰`. -/
def Ftri : Type :=
  OreLocalization (nonZeroDivisors (QuantumTorus ℂ q₃ βtri)) (QuantumTorus ℂ q₃ βtri)

instance : DivisionRing Ftri :=
  inferInstanceAs (DivisionRing (OreLocalization (nonZeroDivisors (QuantumTorus ℂ q₃ βtri))
    (QuantumTorus ℂ q₃ βtri)))

instance : Algebra ℂ Ftri :=
  inferInstanceAs (Algebra ℂ (OreLocalization (nonZeroDivisors (QuantumTorus ℂ q₃ βtri))
    (QuantumTorus ℂ q₃ βtri)))

/-- `ι : T_q(Λ^∆) → F`, `x ↦ x / 1`. -/
def ιtri : (QuantumTorus ℂ q₃ βtri) →ₐ[ℂ] Ftri :=
  { OreLocalization.numeratorRingHom with commutes' := fun _ => rfl }

/-- `ι` is injective. -/
theorem ιtri_injective : Function.Injective ιtri :=
  OreLocalization.numeratorHom_inj fun _ hs => (mem_nonZeroDivisors_iff.1 hs).1

/-- `F` is generated by `ι(T)` as a skew field: `r / s = ι(s)⁻¹ ι(r)`. -/
theorem ιtri_closure : Subfield.closure (Set.range ιtri) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using OreLocalization.ind (R := QuantumTorus ℂ q₃ βtri)
    (S := nonZeroDivisors (QuantumTorus ℂ q₃ βtri)) with | _ r s
  have hs : ιtri s ≠ 0 := by
    rw [← map_zero ιtri]
    exact ιtri_injective.ne (nonZeroDivisors.coe_ne_zero s)
  have h : ιtri s * (show Ftri from r /ₒ s) = ιtri r := OreLocalization.mul_cancel (t := 1)
  refine (congrArg (· ∈ Subfield.closure (Set.range ιtri))
    ((eq_inv_mul_iff_mul_eq₀ hs).2 h)).mpr ?_
  exact Subfield.mul_mem _ (Subfield.inv_mem _ (Subfield.subset_closure ⟨_, rfl⟩))
    (Subfield.subset_closure ⟨_, rfl⟩)

end Triangle

section Seeds

/-- `Z_{a+b} = ω^{−β(a,b)} Z_a Z_b`. -/
theorem monomial_add {ω : ℂˣ} {β : LinearMap.BilinForm ℤ (Ix → ℤ)} (a b : Ix → ℤ) :
    QuantumTorus.monomial ℂ ω β (a + b) = algebraMap ℂ _ ↑(ω ^ (-β a b)) *
      (QuantumTorus.monomial ℂ ω β a * QuantumTorus.monomial ℂ ω β b) := by
  rw [monomial_mul, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
    zpow_zero, Units.val_one, map_one, one_mul]

/-- For `ω^{β(a,b)} = 1`, `T_ω(β) → ℂ[L]`, `Z_a ↦ δ_a`. -/
def toAddMonoidAlgebra {L : Type*} [AddCommGroup L] (ω : ℂˣ) (β : LinearMap.BilinForm ℤ L)
    (h : ∀ a b, ω ^ β a b = 1) : QuantumTorus ℂ ω β →ₐ[ℂ] AddMonoidAlgebra ℂ L :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun a => AddMonoidAlgebra.single a 1, by
    rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, AddMonoidAlgebra.single_mul_single, mul_one,
        h, Units.val_one, map_one, one_mul]
    · simp only [FreeAlgebra.lift_ι_apply, map_one, AddMonoidAlgebra.one_def]⟩

/-- `T_1(Λ^∆) → ℂ[ℤ^∆]` is bijective: basis to basis. -/
theorem toAddMonoidAlgebra_bijective :
    Function.Bijective (toAddMonoidAlgebra 1 βtri fun _ _ => one_zpow _) := by
  have he : (toAddMonoidAlgebra 1 βtri fun _ _ => one_zpow _).toLinearMap =
      ((QuantumTorus.basis 1 βtri).equiv (AddMonoidAlgebra.basis (Ix → ℤ) ℂ)
        (Equiv.refl _)).toLinearMap :=
    (QuantumTorus.basis 1 βtri).ext fun a => by
      rw [AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply, basis_apply,
        Equiv.refl_apply, AddMonoidAlgebra.basis_apply]
      simp only [toAddMonoidAlgebra, QuantumTorus.monomial, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply]
  have := congrArg DFunLike.coe he
  simp only [AlgHom.coe_toLinearMap, LinearEquiv.coe_coe] at this
  rw [this]
  exact LinearEquiv.bijective _

/-- `K₁ = ℂ(x₁, x₂, x₃)`, the fraction field of `T_1(Λ^∆) ≅ ℂ[ℤ^∆]`. -/
abbrev K₁ : Type := FractionRing (AddMonoidAlgebra ℂ (Ix → ℤ))

/-- `ι₁ : T_1(Λ^∆) → K₁`. -/
def ι₁ : QuantumTorus ℂ 1 βtri →ₐ[ℂ] K₁ :=
  (IsScalarTower.toAlgHom ℂ (AddMonoidAlgebra ℂ (Ix → ℤ)) _).comp
    (toAddMonoidAlgebra 1 βtri fun _ _ => one_zpow _)

/-- `ι₁` is injective. -/
theorem ι₁_injective : Function.Injective ι₁ :=
  (IsFractionRing.injective (AddMonoidAlgebra ℂ (Ix → ℤ)) _).comp toAddMonoidAlgebra_bijective.1

/-- `ι₁(T)` generates `K₁` as a field. -/
theorem ι₁_closure : Subfield.closure (Set.range ι₁) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra ℂ (Ix → ℤ)) x
  have hmem : ∀ y : AddMonoidAlgebra ℂ (Ix → ℤ), algebraMap _ K₁ y ∈
      Subfield.closure (Set.range ι₁) := fun y => by
    obtain ⟨z, rfl⟩ := toAddMonoidAlgebra_bijective.2 y
    exact Subfield.subset_closure ⟨z, rfl⟩
  exact Subfield.div_mem _ (hmem a) (hmem b)

/-- `Fr : T_1(Λ^∆) → T_q(Λ^∆)`, `Z_c ↦ Z_{3c}`; an algebra map as `q^{9β} = 1`. -/
def frT : QuantumTorus ℂ 1 βtri →ₐ[ℂ] (QuantumTorus ℂ q₃ βtri) :=
  QuantumTorus.map ((3 : ℕ) • AddMonoidHom.id _) fun a b => by
    have h9 : βtri (3 • a) (3 • b) = 3 * (3 * βtri a b) := by
      rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    show q₃ ^ βtri (3 • a) (3 • b) = 1 ^ βtri a b
    rw [h9, one_zpow, zpow_mul, zpow_ofNat, q₃_pow, one_zpow]

/-- `Fr(Z_c) = Z_{3c}`. -/
theorem frT_monomial (c : Ix → ℤ) :
    frT (QuantumTorus.monomial ℂ 1 βtri c) = QuantumTorus.monomial ℂ q₃ βtri (3 • c) := by
  simp only [frT, QuantumTorus.map, QuantumTorus.monomial, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply]

/-- The image of `Fr` is central. -/
theorem frT_mem_center (x : QuantumTorus ℂ 1 βtri) :
    frT x ∈ Subalgebra.center ℂ (QuantumTorus ℂ q₃ βtri) := by
  have hx := (QuantumTorus.basis 1 βtri).mem_span x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    rw [basis_apply, frT_monomial]
    exact monomial_three_mem_center q₃ βtri q₃_pow c
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx a

end Seeds

end QT.Witnesses.Skein.Cluster
