/-
Tests for the quantum affine algebra in the presentation of Drinfeld and Jimbo.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.CentralSqrt
import Canon.Lemmas.FurtherNotions.DrinfeldBeck
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.RootSystem.QuantumRatio
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.QuantumAffine.DrinfeldJimbo

/-!
# Tests for the quantum affine algebra of Drinfeld and Jimbo

* `CentralSqrt`: the element `t` is central and invertible with `t ^ 2 = z`, and the algebra is
  universal with this property.  If `z` is central and invertible, `1` and `t` are a basis over the
  given algebra.  A new root is adjoined even if `z` has one.  If `z` is not central, its
  commutators go to zero.
* `Affine`, `AffineSqrt`: the relations of the source for all nodes of the extended diagram, and the
  universal property of the algebra with these relations.  The Hopf structure of the source, and the
  map from the quantum group of the simple Lie algebra.  The element `k_δ` is central, the algebra
  with the square root `t` has the basis `1`, `t` over `U_q(ĝ)'`, and `t` is not a root of unity.
* `AgreeOnCommonGenerators`: the quantum loop algebra of a simple Lie algebra and the evaluation
  module of quantum affine `sl(2)` are examples.  Each of the three conditions fails alone in some
  example.
-/

namespace ComparisonTheorems.DrinfeldJimbo

open QuantumGroup

section centralSqrt

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (z : A)

/-- The powers `t ^ n` are central, multiply as powers do, and `t ^ 2 = z`. -/
theorem centralSqrt_t : (∀ n w, Commute (CentralSqrt.t z n) w) ∧ CentralSqrt.t z 0 = 1 ∧
    (∀ m n, CentralSqrt.t z (m + n) = CentralSqrt.t z m * CentralSqrt.t z n) ∧
    CentralSqrt.t z 2 = CentralSqrt.of z z :=
  ⟨CentralSqrt.commute_t z, CentralSqrt.t_zero z, CentralSqrt.t_add z, CentralSqrt.t_two z⟩

/-- The universal property: an algebra map `f` from `A` and a unit `u` that commutes with its image
and has the square `f z` determine an algebra map that sends `t` to `u`. -/
theorem existsUnique_centralSqrt_algHom (f : A →ₐ[ℂ] B) (u : Bˣ) (hu : ∀ a, Commute (f a) u)
    (hz : (u : B) ^ 2 = f z) : ∃! g : CentralSqrt z →ₐ[ℂ] B,
      (∀ a, g (CentralSqrt.of z a) = f a) ∧ g (CentralSqrt.t z 1) = u :=
  ⟨CentralSqrt.lift f u hu hz, ⟨CentralSqrt.lift_of f u hu hz, by simp⟩, fun g hg =>
    CentralSqrt.hom_ext (fun a => by simp [hg.1]) (by simp [hg.2])⟩

/-- If `z` is central and invertible, every element is `a + b t` for exactly one pair of elements
`a`, `b` of `A`. -/
theorem existsUnique_centralSqrt_eq_add (hz : ∀ a, Commute a z) (hu : IsUnit z)
    (w : CentralSqrt z) : ∃! p : A × A,
      w = CentralSqrt.of z p.1 + CentralSqrt.of z p.2 * CentralSqrt.t z 1 := by
  obtain ⟨a, b, rfl⟩ := CentralSqrt.exists_add_mul_t hu w
  exact ⟨(a, b), rfl, fun p hp => Prod.ext_iff.2
    (CentralSqrt.add_mul_t_injective hz hu hp.symm)⟩

/-- A new square root is adjoined even if `z` has one: over `ℂ` and for `z = 1`, the element `t` is
neither `1` nor `-1`. -/
theorem centralSqrt_one_t_ne : CentralSqrt.t (1 : ℂ) 1 ≠ 1 ∧ CentralSqrt.t (1 : ℂ) 1 ≠ -1 := by
  have h := CentralSqrt.t_notMem_range_of (z := (1 : ℂ)) (fun a => Commute.one_right a) isUnit_one
  exact ⟨fun h1 => h ⟨1, by rw [h1, map_one]⟩, fun h1 => h ⟨-1, by rw [h1, map_neg, map_one]⟩⟩

/-- The element `t` is invertible: for `z = 0` the algebra is zero. -/
theorem subsingleton_centralSqrt_zero : Subsingleton (CentralSqrt (0 : A)) := by
  refine subsingleton_of_zero_eq_one ?_
  rw [← CentralSqrt.t_mul_t_neg (0 : A) 2, CentralSqrt.t_two, map_zero, zero_mul]

/-- The element `z` becomes central: its commutators go to zero. -/
theorem centralSqrt_of_commutator (a : A) : CentralSqrt.of z (a * z - z * a) = 0 := by
  rw [map_sub, map_mul, map_mul, ← CentralSqrt.t_two, (CentralSqrt.commute_t z 2 _).eq, sub_self]

end centralSqrt

section affineSqrt

variable {I : Type} [Fintype I] {C : CartanDatum I} (hC : C.IsSimple) (q : ℂˣ)

/-- The elements `k_i` and `k_i⁻¹` are inverse, for all nodes `i` of the extended diagram. -/
theorem k_mul_k_neg (s : ℤˣ) (i : Option I) :
    AffineSqrt.k hC q s i * AffineSqrt.k hC q (-s) i = 1 := by
  rw [AffineSqrt.k, AffineSqrt.k, ← map_mul, Uq.K_mul_K, ← Finsupp.single_add, Units.val_neg,
    add_neg_cancel, Finsupp.single_zero, Uq.K_zero, map_one]

/-- The elements `k_i` commute. -/
theorem k_commute (i j : Option I) : Commute (AffineSqrt.k hC q 1 i) (AffineSqrt.k hC q 1 j) := by
  rw [Commute, SemiconjBy, AffineSqrt.k, AffineSqrt.k, ← map_mul, Uq.K_comm, map_mul]

/-- The relation `k_i x_j^± = q_i ^ (± a_ij) x_j^± k_i`, for all nodes `i`, `j` of the extended
diagram and `q_i = q ^ d_i`. -/
theorem k_mul_x (s : ℤˣ) (i j : Option I) :
    AffineSqrt.k hC q 1 i * AffineSqrt.x hC q s j =
      (((q ^ (extendedDatum hC).d i) ^ ((s : ℤ) * (extendedDatum hC).cartan i j) : ℂˣ) : ℂ) •
        (AffineSqrt.x hC q s j * AffineSqrt.k hC q 1 i) := by
  have hp : q ^ (RootDatum.rootLattice (extendedDatum hC)).pairing j (Finsupp.single i 1) =
      (q ^ (extendedDatum hC).d i) ^ (extendedDatum hC).cartan i j :=
    (congrArg _ ((RootDatum.rootLattice (extendedDatum hC)).pairing_root i j)).trans
      ((zpow_mul _ _ _).trans (by rw [zpow_natCast]))
  rw [AffineSqrt.k, AffineSqrt.x, ← map_mul, ← map_mul, ← map_smul]
  congr 1
  obtain rfl | rfl := Int.units_eq_one_or s
  · rw [if_pos rfl, Units.val_one, Uq.K_mul_E, hp, one_mul]
  · rw [if_neg (by decide), Units.val_one, Uq.K_mul_F, zpow_neg, hp, Units.val_neg, Units.val_one,
      neg_one_mul, zpow_neg]

/-- The commutator of `x_i^+` and `x_i^-`, for all nodes `i` of the extended diagram. -/
theorem x_commutator (i : Option I) :
    AffineSqrt.x hC q 1 i * AffineSqrt.x hC q (-1) i -
        AffineSqrt.x hC q (-1) i * AffineSqrt.x hC q 1 i =
      (((q ^ (extendedDatum hC).d i : ℂˣ) : ℂ) - ((q ^ (extendedDatum hC).d i)⁻¹ : ℂˣ))⁻¹ •
        (AffineSqrt.k hC q 1 i - AffineSqrt.k hC q (-1) i) := by
  simp only [AffineSqrt.x, AffineSqrt.k, if_pos, if_neg (show (-1 : ℤˣ) ≠ 1 by decide), ← map_mul,
    ← map_sub]
  rw [Uq.E_mul_F_sub, map_smul, Units.val_neg, Units.val_one, Finsupp.single_neg]
  rfl

/-- The elements `x_i^+` and `x_j^-` commute for `i ≠ j`. -/
theorem x_commute {i j : Option I} (hij : i ≠ j) :
    Commute (AffineSqrt.x hC q 1 i) (AffineSqrt.x hC q (-1) j) := by
  rw [Commute, SemiconjBy, AffineSqrt.x, AffineSqrt.x, if_pos rfl, if_neg (by decide), ← map_mul,
    Uq.E_mul_F_comm hij, map_mul]

/-- The quantum Serre relations, for all nodes `i ≠ j` of the extended diagram. -/
theorem x_serre (s : ℤˣ) {i j : Option I} (hij : i ≠ j) :
    ∑ r ∈ Finset.range ((1 - (extendedDatum hC).cartan i j).toNat + 1),
      ((-1 : ℂ) ^ r * qBinomial (q ^ (extendedDatum hC).d i)
        (1 - (extendedDatum hC).cartan i j).toNat r) •
        (AffineSqrt.x hC q s i ^ ((1 - (extendedDatum hC).cartan i j).toNat - r) *
          AffineSqrt.x hC q s j * AffineSqrt.x hC q s i ^ r) = 0 := by
  change qSerre ℂ _ _ _ _ = 0
  rw [AffineSqrt.x, AffineSqrt.x, ← map_qSerre]
  split_ifs
  · exact (congrArg _ (Uq.qSerre_E hij)).trans (map_zero _)
  · exact (congrArg _ (Uq.qSerre_F hij)).trans (map_zero _)

open scoped TensorProduct in
open Coalgebra HopfAlgebra in
/-- The quantum affine algebra is a Hopf algebra with the coproduct, the counit and the antipode of
the source. -/
theorem affine_hopf (i : Option I) :
    letI x : Affine hC q := Uq.E ℂ q _ i
    letI y : Affine hC q := Uq.F ℂ q _ i
    letI k : Affine hC q := Uq.K ℂ q _ (Finsupp.single i 1)
    letI k' : Affine hC q := Uq.K ℂ q _ (-Finsupp.single i 1)
    (comul (R := ℂ) x = x ⊗ₜ k + 1 ⊗ₜ x ∧ comul (R := ℂ) y = y ⊗ₜ 1 + k' ⊗ₜ y ∧
      comul (R := ℂ) k = k ⊗ₜ k) ∧
    (counit (R := ℂ) x = 0 ∧ counit (R := ℂ) y = 0 ∧ counit (R := ℂ) k = 1) ∧
    antipode ℂ x = -(x * k') ∧ antipode ℂ y = -(k * y) ∧ antipode ℂ k = k' :=
  have h := (Uq.uniqueHopfAlgebra ℂ q (RootDatum.rootLattice (extendedDatum hC))).default.2.2
  have h1 := h.1 (Finsupp.single i 1)
  have h2 := h.2 i
  ⟨⟨h2.1, h2.2.1, h1.1⟩, ⟨h2.2.2.1, h2.2.2.2.1, h1.2.1⟩, h2.2.2.2.2.1, h2.2.2.2.2.2, h1.2.2⟩

/-- The elements `t` and `t⁻¹` are inverse. -/
theorem t_mul_t_neg (s : ℤˣ) : AffineSqrt.t hC q s * AffineSqrt.t hC q (-s) = 1 :=
  CentralSqrt.t_mul_t_neg _ _

/-- The element `t` is central. -/
theorem t_commute (s : ℤˣ) (w : AffineSqrt hC q) : Commute (AffineSqrt.t hC q s) w :=
  CentralSqrt.commute_t _ _ w

/-- The element `k_δ` is the product of the `k_i ^ a_i` over the nodes of the extended diagram, with
the coefficients `a_i` of the null root. -/
theorem K_nullRoot : (Uq.K ℂ q _ (nullRoot C) : Affine hC q) = Finset.univ.noncommProd
    (fun i => (Uq.K ℂ q _ (Finsupp.single i 1) : Affine hC q) ^ (nullRoot C i).toNat)
    (fun _ _ _ _ _ => (show Commute _ _ from Uq.K_comm _ _).pow_pow _ _) := by
  let g : Multiplicative (Option I →₀ ℤ) →* Affine hC q :=
    { toFun := fun μ => Uq.K ℂ q _ μ.toAdd
      map_one' := Uq.K_zero
      map_mul' := fun μ ν => (Uq.K_mul_K _ _).symm }
  have hδ (i : Option I) : 0 ≤ nullRoot C i := by
    classical
    have := C.highestRoot_nonneg
    cases i with
    | none => simp [nullRoot]
    | some i => simpa [nullRoot, Finsupp.single_apply] using this i
  have h (i : Option I) : (Uq.K ℂ q _ (Finsupp.single i 1) : Affine hC q) ^ (nullRoot C i).toNat =
      g (Multiplicative.ofAdd (Finsupp.single i (nullRoot C i))) := by
    rw [← Uq.K_nsmul, Finsupp.smul_single, nsmul_one, Int.toNat_of_nonneg (hδ i)]
    rfl
  simp only [h]
  rw [← Finset.map_noncommProd _ _ (fun _ _ _ _ _ => Commute.all _ _), Finset.noncommProd_eq_prod,
    ← ofAdd_sum, Finsupp.univ_sum_single]
  rfl

/-- The square of `t` is `k_δ = ∏ k_i ^ a_i`, the product over the nodes of the extended diagram,
with the coefficients `a_i` of the null root. -/
theorem t_sq : AffineSqrt.t hC q 1 ^ 2 =
    Finset.univ.noncommProd (fun i => AffineSqrt.k hC q 1 i ^ (nullRoot C i).toNat)
      (fun _ _ _ _ _ => (k_commute hC q _ _).pow_pow _ _) := by
  rw [pow_two]
  refine (CentralSqrt.t_add _ 1 1).symm.trans ((CentralSqrt.t_two _).trans ?_)
  refine (congrArg _ (K_nullRoot hC q)).trans ((Finset.map_noncommProd _ _ _ _).trans ?_)
  simp only [map_pow]
  rfl

/-- The relations of `U_q(ĝ)'`, for elements `X^±_i` and units `K_i` of a complex algebra.  Here `i`
and `j` run through the nodes of the extended diagram, and `q_i = q ^ d_i`. -/
structure AffineRelations {B : Type*} [Ring B] [Algebra ℂ B] (X : ℤˣ → Option I → B)
    (K : Option I → Bˣ) : Prop where
  /-- The `K_i` commute. -/
  commute_K (i j : Option I) : Commute (K i) (K j)
  /-- Conjugation by `K_i` multiplies `X^±_j` by `q_i ^ (± a_ij)`. -/
  conj_X (s : ℤˣ) (i j : Option I) : (K i : B) * X s j * ((K i)⁻¹ : Bˣ) =
    (((q ^ (extendedDatum hC).d i) ^ ((s : ℤ) * (extendedDatum hC).cartan i j) : ℂˣ) : ℂ) • X s j
  /-- The commutator of `X^+_i` and `X^-_i`. -/
  commutator_X (i : Option I) : X 1 i * X (-1) i - X (-1) i * X 1 i =
    (((q ^ (extendedDatum hC).d i : ℂˣ) : ℂ) - ((q ^ (extendedDatum hC).d i)⁻¹ : ℂˣ))⁻¹ •
      ((K i : B) - ((K i)⁻¹ : Bˣ))
  /-- The elements `X^+_i` and `X^-_j` commute for `i ≠ j`. -/
  commute_X (i j : Option I) (hij : i ≠ j) : X 1 i * X (-1) j = X (-1) j * X 1 i
  /-- The quantum Serre relations. -/
  serre (s : ℤˣ) (i j : Option I) (hij : i ≠ j) :
    ∑ r ∈ Finset.range ((1 - (extendedDatum hC).cartan i j).toNat + 1),
      ((-1 : ℂ) ^ r * qBinomial (q ^ (extendedDatum hC).d i)
        (1 - (extendedDatum hC).cartan i j).toNat r) •
        (X s i ^ ((1 - (extendedDatum hC).cartan i j).toNat - r) * X s j * X s i ^ r) = 0

section universalProperty

variable {hC q} {B : Type*} [Ring B] [Algebra ℂ B] {X : ℤˣ → Option I → B} {K : Option I → Bˣ}

/-- **The universal property of `U_q(ĝ)'`.**  Elements and units that satisfy the relations are the
values of exactly one algebra map at the generators. -/
theorem existsUnique_affine_algHom (h : AffineRelations hC q X K) :
    ∃! f : Affine hC q →ₐ[ℂ] B, ∀ i, f (Uq.E ℂ q _ i) = X 1 i ∧ f (Uq.F ℂ q _ i) = X (-1) i ∧
      f (Uq.K ℂ q _ (Finsupp.single i 1)) = K i :=
  ⟨Uq.liftRootLattice (X 1) (X (-1)) K h.commute_K (fun i j => by simpa using h.conj_X 1 i j)
      (fun i j => by simpa using h.conj_X (-1) i j) h.commutator_X h.commute_X (h.serre 1)
      (h.serre (-1)),
    fun i => ⟨Uq.liftRootLattice_E .., Uq.liftRootLattice_F .., Uq.liftRootLattice_K_single ..⟩,
    fun f hf => Uq.hom_ext_rootLattice (fun i => (hf i).1.trans (Uq.liftRootLattice_E ..).symm)
      (fun i => (hf i).2.1.trans (Uq.liftRootLattice_F ..).symm)
      fun i => (hf i).2.2.trans (Uq.liftRootLattice_K_single ..).symm⟩

/-- **The universal property of the algebra with the square root.**  Let `T` be a unit that commutes
with the elements `X^±_i` and the units `K_i`, with `T ^ 2 = ∏ K_i ^ a_i`.  If the `X^±_i` and the
`K_i` satisfy the relations, there is exactly one algebra map with these values at the generators
and with the value `T` at `t`. -/
theorem existsUnique_affineSqrt_algHom (h : AffineRelations hC q X K) (T : Bˣ)
    (hX : ∀ s i, Commute (X s i) T) (hK : ∀ i, Commute (K i : B) T)
    (hT : (T : B) ^ 2 = Finset.univ.noncommProd (fun i => (K i : B) ^ (nullRoot C i).toNat)
      fun _ _ _ _ _ => (h.commute_K _ _).units_val.pow_pow _ _) :
    ∃! ψ : AffineSqrt hC q →ₐ[ℂ] B, (∀ s i, ψ (AffineSqrt.x hC q s i) = X s i) ∧
      (∀ i, ψ (AffineSqrt.k hC q 1 i) = K i) ∧ ψ (AffineSqrt.t hC q 1) = T := by
  obtain ⟨f, hf, hu⟩ := existsUnique_affine_algHom h
  have hc (a : Affine hC q) : Commute (f a) T := by
    have h1 : (MulSemiringAction.toAlgHom ℂ B (ConjAct.toConjAct T)).comp f = f := hu _ fun i => by
      have hb {b : B} (hb : Commute b T) :
          MulSemiringAction.toAlgHom ℂ B (ConjAct.toConjAct T) b = b := by
        rw [MulSemiringAction.toAlgHom_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct,
          ← hb.eq, Units.mul_inv_cancel_right]
      simp only [AlgHom.comp_apply, (hf i).1, (hf i).2.1, (hf i).2.2]
      exact ⟨hb (hX 1 i), hb (hX (-1) i), hb (hK i)⟩
    have h2 := DFunLike.congr_fun h1 a
    rw [AlgHom.comp_apply, MulSemiringAction.toAlgHom_apply, ConjAct.units_smul_def,
      ConjAct.ofConjAct_toConjAct, Units.mul_inv_eq_iff_eq_mul] at h2
    exact h2.symm
  have hδ : (T : B) ^ 2 = f (Uq.K ℂ q _ (nullRoot C)) := by
    refine hT.trans (.trans ?_ (congrArg f (K_nullRoot hC q)).symm)
    refine .trans ?_ (Finset.map_noncommProd _ _ _ f).symm
    simp only [map_pow, (hf _).2.2]
  have hx (s : ℤˣ) (i : Option I) :
      CentralSqrt.lift f T hc hδ (AffineSqrt.x hC q s i) = X s i := by
    rw [AffineSqrt.x, CentralSqrt.lift_of]
    obtain rfl | rfl := Int.units_eq_one_or s
    exacts [(hf i).1, (hf i).2.1]
  have hk (i : Option I) : CentralSqrt.lift f T hc hδ (AffineSqrt.k hC q 1 i) = K i :=
    (CentralSqrt.lift_of ..).trans (hf i).2.2
  have ht : CentralSqrt.lift f T hc hδ (AffineSqrt.t hC q 1) = T := by
    rw [AffineSqrt.t, CentralSqrt.lift_t, Units.val_one, zpow_one]
  exact ⟨CentralSqrt.lift f T hc hδ, ⟨hx, hk, ht⟩, fun g hg => AffineSqrt.hom_ext
    (fun s i => (hg.1 s i).trans (hx s i).symm) (fun i => (hg.2.1 i).trans (hk i).symm)
    (hg.2.2.trans ht.symm)⟩

end universalProperty

/-- The quantum group of the simple Lie algebra `𝔤` maps to `U_q(ĝ)'`: its generators go to the
generators with the same names, at the nodes other than `0`. -/
theorem existsUnique_algHom_affine : ∃! f : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] Affine hC q,
    ∀ i, f (Uq.E ℂ q _ i) = Uq.E ℂ q _ (some i) ∧ f (Uq.F ℂ q _ i) = Uq.F ℂ q _ (some i) ∧
      f (Uq.K ℂ q _ (Finsupp.single i 1)) = Uq.K ℂ q _ (Finsupp.single (some i) 1) := by
  have hp (i : I) (μ : I →₀ ℤ) :
      (RootDatum.rootLattice (extendedDatum hC)).pairing (some i) (μ.mapDomain some) =
        (RootDatum.rootLattice C).pairing i μ := by
    refine DFunLike.congr_fun (f := ((RootDatum.rootLattice (extendedDatum hC)).pairing
      (some i)).comp (Finsupp.mapDomain.addMonoidHom some)) (Finsupp.addHom_ext fun j n => ?_) μ
    simp [RootDatum.rootLattice, extendedDatum]
  obtain ⟨φ, hφ⟩ : ∃ φ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] Affine hC q, ∀ i,
      φ (Uq.E ℂ q _ i) = Uq.E ℂ q _ (some i) ∧ φ (Uq.F ℂ q _ i) = Uq.F ℂ q _ (some i) ∧
        φ (Uq.K ℂ q _ (Finsupp.single i 1)) = Uq.K ℂ q _ (Finsupp.single (some i) 1) := by
    refine ⟨Uq.lift (fun i => Uq.E ℂ q _ (some i)) (fun i => Uq.F ℂ q _ (some i))
      (fun μ => Uq.K ℂ q _ (μ.mapDomain some)) (by simp)
      (fun μ ν => by rw [Uq.K_mul_K, Finsupp.mapDomain_add]) (fun μ i => by rw [Uq.K_mul_E, hp])
      (fun μ i => by rw [Uq.K_mul_F, hp]) (fun i => (Uq.E_mul_F_sub (some i)).trans ?_)
      (fun i j h => Uq.E_mul_F_comm ((Option.some_injective I).ne h))
      (fun i j h => Uq.qSerre_E (i := some i) (j := some j) ((Option.some_injective I).ne h))
      (fun i j h => Uq.qSerre_F (i := some i) (j := some j) ((Option.some_injective I).ne h)),
      fun i => ⟨Uq.lift_E .., Uq.lift_F .., (Uq.lift_K ..).trans ?_⟩⟩
    · have h1 : (RootDatum.rootLattice (extendedDatum hC)).root (some i) =
          ((RootDatum.rootLattice C).root i).mapDomain some := (Finsupp.mapDomain_single ..).symm
      rw [h1, ← Finsupp.mapDomain.addMonoidHom_apply, ← map_neg]
      rfl
    · rw [Finsupp.mapDomain_single]
  exact ⟨φ, hφ, fun f hf => Uq.hom_ext_rootLattice (fun i => (hf i).1.trans (hφ i).1.symm)
    (fun i => (hf i).2.1.trans (hφ i).2.1.symm) fun i => (hf i).2.2.trans (hφ i).2.2.symm⟩

/-- The algebra with the square root is free over `U_q(ĝ)'` with the basis `1`, `t`. -/
theorem existsUnique_affineSqrt_eq_add (w : AffineSqrt hC q) : ∃! p : Affine hC q × Affine hC q,
    w = CentralSqrt.of _ p.1 + CentralSqrt.of _ p.2 * CentralSqrt.t _ 1 :=
  existsUnique_centralSqrt_eq_add _ (commute_K_nullRoot hC q) (Uq.isUnit_K _) w

/-- `U_q(ĝ)'` is a subalgebra. -/
theorem affineSqrt_of_injective :
    Function.Injective (CentralSqrt.of (Uq.K ℂ q _ (nullRoot C) : Affine hC q)) :=
  CentralSqrt.of_injective (commute_K_nullRoot hC q) (Uq.isUnit_K _)

/-- The element `t` is not a root of unity. -/
theorem affineSqrt_t_ne_one {n : ℤ} (hn : n ≠ 0) :
    CentralSqrt.t (Uq.K ℂ q _ (nullRoot C) : Affine hC q) n ≠ 1 := by
  intro h
  have hc := commute_K_nullRoot hC q
  have hk : IsUnit (Uq.K ℂ q _ (nullRoot C) : Affine hC q) := Uq.isUnit_K _
  have h2 := CentralSqrt.t_two_mul hk.unit n
  rw [hk.unit_spec, two_mul, CentralSqrt.t_add, h, one_mul, ← map_one (CentralSqrt.of _)] at h2
  have h3 : hk.unit ^ n.natAbs = 1 :=
    pow_natAbs_eq_one.2 (Units.ext (CentralSqrt.of_injective hc hk h2).symm)
  have h4 := congrArg Units.val h3
  rw [Units.val_pow_eq_pow_val, hk.unit_spec, ← Uq.K_nsmul, Units.val_one, ← Uq.K_zero] at h4
  have h5 := DFunLike.congr_fun (Uq.K_injective ℂ q _ h4) none
  simp [nullRoot, hn] at h5

end affineSqrt

section agreeOnCommonGenerators

variable {I : Type} [Fintype I] {C : CartanDatum I} (hC : C.IsSimple) {q : ℂˣ}

/-- If two maps agree on the common generators, so do their composites with an algebra map. -/
theorem AgreeOnCommonGenerators.comp {B B' : Type*} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
    {φ : QuantumAffine C q →ₐ[ℂ] B} {ψ : AffineSqrt hC q →ₐ[ℂ] B} (h : AgreeOnCommonGenerators φ ψ)
    (f : B →ₐ[ℂ] B') : AgreeOnCommonGenerators (f.comp φ) (f.comp ψ) :=
  ⟨fun s i => congrArg f (h.map_k s i), fun s i => congrArg f (h.map_x s i),
    fun s => congrArg f (h.map_cHalf s)⟩

/-- Maps that agree on the common generators send `c` to the image of `k_δ`. -/
theorem agree_c {B : Type*} [Ring B] [Algebra ℂ B] {φ : QuantumAffine C q →ₐ[ℂ] B}
    {ψ : AffineSqrt hC q →ₐ[ℂ] B} (h : AgreeOnCommonGenerators φ ψ) :
    φ (QuantumAffine.cHalf C q 1) ^ 2 =
      Finset.univ.noncommProd (fun i => ψ (AffineSqrt.k hC q 1 i) ^ (nullRoot C i).toNat)
        (fun _ _ _ _ _ => ((k_commute hC q _ _).map ψ).pow_pow _ _) := by
  rw [h.map_cHalf, ← map_pow, t_sq]
  refine (Finset.map_noncommProd _ _ _ ψ).trans ?_
  simp only [map_pow]

/-- Example: the quantum loop algebra of a simple Lie algebra. -/
theorem exists_agree_toLoop (hq : ¬ IsOfFinOrder q) :
    ∃ ψ : AffineSqrt hC q →ₐ[ℂ] QuantumAffine.QuantumLoop C q,
      AgreeOnCommonGenerators (QuantumAffine.toLoop C q) ψ := by
  classical
  obtain ⟨l, j, -, -, hpath, -⟩ :=
    QuantumAffine.exists_path_commutator.{0} hC.1 hC.2.1 (QuantumAffine.not_isOfFinOrder_qPow hq)
  obtain ⟨Ψ, hK, hE, hF⟩ : ∃ Ψ : Affine hC q →ₐ[ℂ] QuantumAffine.QuantumLoop C q,
      (∀ μ, Ψ (Uq.K ℂ q _ μ) = QuantumAffine.toLoop C q
        (QuantumAffine.kWeight C q (C.finiteWeight μ) : QuantumAffine C q)) ∧
      (∀ i, Ψ (Uq.E ℂ q _ (some i)) = QuantumAffine.toLoop C q (QuantumAffine.x C q 1 i 0)) ∧
      ∀ i, Ψ (Uq.F ℂ q _ (some i)) = QuantumAffine.toLoop C q (QuantumAffine.x C q (-1) i 0) :=
    have ⟨Ψ, hΨ⟩ := QuantumAffine.exists_isAffineHom hC.1 hC.2.1 hq hpath
    ⟨Ψ, hΨ.map_K, hΨ.map_E, hΨ.map_F⟩
  have h0 : C.finiteWeight (nullRoot C) = 0 := by
    funext i
    simp [CartanDatum.finiteWeight_apply, nullRoot, Finsupp.single_apply]
  have hc := QuantumAffine.CategoryO.toLoop_cHalf_one C q
  refine ⟨CentralSqrt.lift Ψ 1 (fun a => Commute.one_right _) ?_, fun s i => ?_, fun s i => ?_,
    fun s => ?_⟩
  · rw [hK, h0, QuantumAffine.kWeight_zero, Units.val_one, Units.val_one, map_one,
      one_pow]
  · rw [AffineSqrt.k, CentralSqrt.lift_of, hK]
    congr 1
    obtain rfl | rfl := Int.units_eq_one_or s
    · rw [Units.val_one, CartanDatum.finiteWeight_single_some, QuantumAffine.kWeight_single,
        zpow_one]
      rfl
    · rw [Units.val_neg, Units.val_one, Finsupp.single_neg, map_neg,
        CartanDatum.finiteWeight_single_some, ← Pi.single_neg, QuantumAffine.kWeight_single,
        zpow_neg_one]
      rfl
  · rw [AffineSqrt.x, CentralSqrt.lift_of]
    obtain rfl | rfl := Int.units_eq_one_or s
    exacts [(hE i).symm, (hF i).symm]
  · rw [AffineSqrt.t, CentralSqrt.lift_t, one_zpow, Units.val_one]
    obtain rfl | rfl := Int.units_eq_one_or s
    · exact hc
    · have h := congrArg (QuantumAffine.toLoop C q)
        (QuantumAffine.mk_eq_of_rel (C := C) (q := q) (.inl ⟨1, rfl, rfl⟩))
      rw [map_mul, map_mul, map_one, map_one] at h
      exact ((one_mul _).symm.trans (congrArg (· * _) hc.symm)).trans h

/-- Example: the evaluation module of quantum affine `sl(2)`. -/
theorem exists_agree_evalRep (hq : ¬ IsOfFinOrder q) (a : ℂˣ)
    (hv : (QuantumAffine.qPow (CartanDatum.typeA 1) q 0 : ℂ) -
      ((QuantumAffine.qPow (CartanDatum.typeA 1) q 0)⁻¹ : ℂˣ) ≠ 0) :
    ∃ ψ : AffineSqrt CartanDatum.isSimple_typeA1 q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      AgreeOnCommonGenerators (QuantumAffine.evalRep (CartanDatum.typeA 1) q a hv) ψ := by
  obtain ⟨ψ, hψ⟩ := exists_agree_toLoop CartanDatum.isSimple_typeA1 hq
  let f : QuantumAffine.QuantumLoop (CartanDatum.typeA 1) q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    RingQuot.liftAlgHom ℂ ⟨QuantumAffine.evalRep (CartanDatum.typeA 1) q a hv, by
      rintro _ _ ⟨rfl, rfl⟩
      simp [QuantumAffine.evalRep, QuantumAffine.cHalf, QuantumAffine.freeC, QuantumAffine.evalGen]⟩
  refine ⟨f.comp ψ, ?_⟩
  convert hψ.comp _ f
  exact (AlgHom.ext fun u => RingQuot.liftAlgHom_mkAlgHom_apply ..).symm

omit [Fintype I] in
/-- The trivial map sends the `k_i^{±1}` and `c^{±1/2}` to `1`, and the `x^±_{i,r}` to `0`. -/
theorem trivialHom_values (s : ℤˣ) (i : I) (r : ℤ) :
    QuantumAffine.trivialHom C q (QuantumAffine.k C q s i) = 1 ∧
      QuantumAffine.trivialHom C q (QuantumAffine.x C q s i r) = 0 ∧
      QuantumAffine.trivialHom C q (QuantumAffine.cHalf C q s) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> exact (QuantumAffine.lift_mk _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The condition on `c^{1/2}` fails alone: the trivial maps to the complex numbers, with the value
`-1` at `t`. -/
theorem exists_not_agree_cHalf : ∃ (φ : QuantumAffine C q →ₐ[ℂ] ℂ)
    (ψ : AffineSqrt hC q →ₐ[ℂ] ℂ),
    (∀ s i, φ (QuantumAffine.k C q s i) = ψ (AffineSqrt.k hC q s (some i))) ∧
      (∀ s i, φ (QuantumAffine.x C q s i 0) = ψ (AffineSqrt.x hC q s (some i))) ∧
      ¬ AgreeOnCommonGenerators φ ψ := by
  refine ⟨QuantumAffine.trivialHom C q, CentralSqrt.lift (Uq.trivialHom q _) (-1)
    (fun _ => Commute.all _ _) (by simp), fun s i => ?_, fun s i => ?_, fun h => ?_⟩
  · rw [AffineSqrt.k, CentralSqrt.lift_of, Uq.trivialHom_K, (trivialHom_values s i 0).1]
  · rw [(trivialHom_values s i 0).2.1, AffineSqrt.x, CentralSqrt.lift_of]
    split_ifs <;> simp
  · have h1 := h.map_cHalf 1
    rw [(trivialHom_values 1 hC.2.2.choose 0).2.2, AffineSqrt.t, CentralSqrt.lift_t, Units.val_one,
      zpow_one] at h1
    norm_num at h1

/-- The condition on the `k_i` fails alone: the trivial map and a sign character. -/
theorem exists_not_agree_k : ∃ (φ : QuantumAffine C q →ₐ[ℂ] ℂ)
    (ψ : AffineSqrt hC q →ₐ[ℂ] ℂ),
    (∀ s i, φ (QuantumAffine.x C q s i 0) = ψ (AffineSqrt.x hC q s (some i))) ∧
      (∀ s, φ (QuantumAffine.cHalf C q s) = ψ (AffineSqrt.t hC q s)) ∧
      ¬ AgreeOnCommonGenerators φ ψ := by
  obtain ⟨i₀, -⟩ := hC.2.2
  let n : (Option I →₀ ℤ) →+ ℤ :=
    Finsupp.applyAddHom (some i₀) - C.highestRoot i₀ • Finsupp.applyAddHom none
  have hn : n (nullRoot C) = 0 := by
    classical
    simp [n, nullRoot, Finsupp.single_apply]
  refine ⟨QuantumAffine.trivialHom C q, CentralSqrt.lift (Uq.signHom q _ n) 1
    (fun _ => Commute.all _ _) (by simp [hn]), fun s i => ?_, fun s => ?_, fun h => ?_⟩
  · rw [(trivialHom_values s i 0).2.1, AffineSqrt.x, CentralSqrt.lift_of]
    split_ifs <;> simp
  · rw [(trivialHom_values s i₀ 0).2.2, AffineSqrt.t, CentralSqrt.lift_t, one_zpow, Units.val_one]
  · have h1 := h.map_k 1 i₀
    rw [(trivialHom_values 1 i₀ 0).1, AffineSqrt.k, CentralSqrt.lift_of, Uq.signHom_K] at h1
    have h2 : Finsupp.single (some i₀) (1 : ℤ) none = 0 := Finsupp.single_eq_of_ne (by simp)
    norm_num [n, h2] at h1

/-- The condition on the `x^±_{i,0}` fails alone: the evaluation module of quantum affine `sl(2)`,
and the same module in another basis. -/
theorem exists_not_agree_x (hq : ¬ IsOfFinOrder q) :
    ∃ (φ : QuantumAffine (CartanDatum.typeA 1) q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (ψ : AffineSqrt CartanDatum.isSimple_typeA1 q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      (∀ s i, φ (QuantumAffine.k _ q s i) = ψ (AffineSqrt.k _ q s (some i))) ∧
      (∀ s, φ (QuantumAffine.cHalf _ q s) = ψ (AffineSqrt.t _ q s)) ∧
      ¬ AgreeOnCommonGenerators φ ψ := by
  have hv := _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder
    (QuantumAffine.not_isOfFinOrder_qPow (C := CartanDatum.typeA 1) hq 0)
  rw [← Units.val_inv_eq_inv_val] at hv
  obtain ⟨ψ, hψ⟩ := exists_agree_evalRep hq 1 hv
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  let f : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    MulSemiringAction.toAlgHom ℂ _ (ConjAct.toConjAct u)
  have hf (b : Matrix (Fin 2) (Fin 2) ℂ) : f b = u * b * (u⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) := rfl
  have hgen (g : QuantumAffine.Gen (Fin 1)) : QuantumAffine.evalRep (CartanDatum.typeA 1) q 1 hv
      (QuantumAffine.mk _ q (FreeAlgebra.ι ℂ g)) = QuantumAffine.evalGen _ q 1 g :=
    (QuantumAffine.lift_mk _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  refine ⟨f.comp (QuantumAffine.evalRep _ q 1 hv), ψ, fun s i => ?_, fun s => ?_, fun h => ?_⟩
  · rw [← hψ.map_k, AlgHom.comp_apply, hf, QuantumAffine.k, QuantumAffine.freeK, hgen]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [QuantumAffine.evalGen, u, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]
  · rw [← hψ.map_cHalf, AlgHom.comp_apply, hf, QuantumAffine.cHalf, QuantumAffine.freeC, hgen]
    exact (congrArg (· * _) (mul_one _)).trans (Units.mul_inv u)
  · have h1 := (h.map_x 1 0).trans (hψ.map_x 1 0).symm
    rw [AlgHom.comp_apply, hf, QuantumAffine.x, QuantumAffine.freeX, hgen] at h1
    have h2 := congrFun (congrFun h1 0) 1
    norm_num [QuantumAffine.evalGen, u] at h2

end agreeOnCommonGenerators

end ComparisonTheorems.DrinfeldJimbo
