import Canon.Other.Proofs.HopfAlgebra.NegligibleModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.AffineAlternatingSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.BlockLinkage
import Canon.Other.Proofs.Lemmas.QuantumGroup.CharacterEvaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominatorProduct

/-!
# Negligible modules and alternating sums over the affine Weyl group

An endomorphism of a module with a Weyl filtration that is a scalar on each layer has, composed
with `K_{2ρ}`, the sum of the scalars times the quantum dimensions of the layers as trace. For the
monodromy traced over the Weyl module of weight `q` this is, after Weyl's formula, the value at
`q + ρ` of an alternating sum of characters. If the module is negligible it vanishes for all `q`,
and by the independence of characters so does the alternating sum over the affine Weyl group of
the multiplicities of the layers.

## Main statements

* `Canon.LusztigSpecialisation.trace_pivotalElement_mul_eq_sum`
* `Canon.LusztigSpecialisation.finsum_weylMultiplicity_eq_zero_of_isNegligibleModule`
-/

noncomputable section

open Finsupp TensorProduct Module

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] {s ζ : kˣ}

/-- The translations of the affine Weyl group at the order of `ζ ^ g` have trivial characters. -/
theorem IsFiniteType.affineTranslations_le_trivialWeights (h : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) :
    D.affineTranslations (orderOf (ζ ^ D.symmetriserGcd)) ≤ D.trivialWeights s := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨j, rfl⟩ η
  set u := ζ ^ D.symmetriserGcd with hu
  set T := (D.translationMultiple (orderOf u) j : ℤ) with hT
  have hj : Nonempty I := ⟨j⟩
  have h2 : (orderOf u : ℤ) ∣ 2 * (T * (D.d j / D.symmetriserGcd : ℕ)) := by
    refine dvd_trans ?_ (mul_dvd_mul_left 2 (D.dvd_translationMultiple_mul j))
    rw [reducedOrder]
    have : orderOf u ∣ 2 * (orderOf u / Nat.gcd (orderOf u) 2) := by
      obtain ⟨c, hc⟩ := Nat.gcd_dvd_right (orderOf u) 2
      exact Dvd.intro c (by
        conv_rhs => arg 1; rw [hc]
        conv_lhs => arg 1; rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf u) 2)]
        ring)
    exact_mod_cast this
  obtain ⟨c, hc⟩ := h2
  have hd : (D.d j : ℤ) = (D.symmetriserGcd : ℤ) * (D.d j / D.symmetriserGcd : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (D.symmetriserGcd_dvd j)).symm
  have hexp : 2 * ((D.symmetriserGcd : ℤ) *
      D.weightExponent η (T • D.weightLattice.root j)) =
      (D.weightDenominator : ℤ) * ((D.symmetriserGcd : ℤ) * ((orderOf u : ℤ) * (c * η j))) := by
    have e := h.gcd_mul_weightExponent_root η j
    rw [RootDatum.rootHom_single, one_smul] at e
    rw [weightExponent_zsmul_right, mul_left_comm (D.symmetriserGcd : ℤ), e, hd]
    linear_combination ((D.weightDenominator : ℤ) * D.symmetriserGcd * η j) * hc
  simp only [monodromyCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [hexp, zpow_mul, zpow_natCast, hs, zpow_mul, zpow_natCast, ← hu, zpow_mul, zpow_natCast,
    pow_orderOf_eq_one, one_zpow, Units.val_one]

/-- For two weights in one coset of the root lattice the characters agree exactly when the weights
differ by a translation. -/
theorem IsFiniteType.monodromyCharacter_eq_iff (h : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) {x y : I → ℤ}
    (hxy : ∃ b, y - x = D.weightLattice.rootHom b) :
    D.monodromyCharacter s y = D.monodromyCharacter s x ↔
      y - x ∈ D.affineTranslations (orderOf (ζ ^ D.symmetriserGcd)) := by
  have hsplit : ∀ η : Multiplicative (I → ℤ), D.monodromyCharacter s y η =
      D.monodromyCharacter s x η * D.monodromyCharacter s (y - x) η := fun η => by
    rw [← ofAdd_toAdd η, ← monodromyCharacter_add_left, add_sub_cancel]
  constructor
  · obtain ⟨b, hb⟩ := hxy
    rw [hb]
    refine fun e => h.rootHom_mem_affineTranslations hs (MonoidHom.ext fun η => ?_)
    have e' := (hsplit η).symm.trans ((DFunLike.congr_fun e η).trans (mul_one _).symm)
    rw [hb] at e'
    exact mul_left_cancel₀ ((Group.isUnit η).map _).ne_zero e'
  · intro ht
    refine MonoidHom.ext fun η => ?_
    rw [hsplit, ← ofAdd_toAdd η,
      mem_trivialWeights.1 (h.affineTranslations_le_trivialWeights hs ht), mul_one]

/-- If a sum of alternating sums of characters vanishes at every strictly dominant weight, each
character occurs in it with total sign zero. -/
theorem IsFiniteType.sum_det_eq_zero [CharZero k] (h : D.IsFiniteType) (hs : IsOfFinOrder s)
    [Fintype D.weightLattice.weylGroup] {ι : Type*} [Fintype ι] (y : ι → I → ℤ)
    (hzero : ∀ q : I → ℕ,
      ∑ j, D.alternatingCharacter s (y j) ((fun i => (q i : ℤ)) + D.weylVector) = 0)
    (χ : Multiplicative (I → ℤ) →* k) :
    open scoped Classical in
    ∑ j, ∑ v : D.weightLattice.weylGroup,
      (if D.monodromyCharacter s (v.1 (y j)) = χ then (LinearEquiv.det v.1 : ℤ) else 0) = 0 := by
  classical
  -- the sum vanishes at every weight
  have hall : ∀ z, ∑ j, D.alternatingCharacter s (y j) z = 0 := fun z => by
    have := finite_quotient_trivialWeights (D := D) hs
    set N := (D.trivialWeights s).index
    have hN : 1 ≤ (N : ℤ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 AddSubgroup.index_ne_zero_of_finite
    set b : I → ℤ := fun i => |z i| + 1
    have ht : N • b ∈ D.trivialWeights s := AddSubgroup.nsmul_index_mem _ b
    have hpos : ∀ i, 1 ≤ (z + N • b) i := fun i => by
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      simp only [b]
      nlinarith [neg_abs_le (z i), mul_le_mul_of_nonneg_right hN (abs_nonneg (z i))]
    have e : (fun i => (((z + N • b) i - 1).toNat : ℤ)) + D.weylVector = z + N • b :=
      funext fun i => by
        have := hpos i
        rw [Pi.add_apply, show D.weylVector i = 1 from rfl, Int.toNat_of_nonneg (by linarith)]
        ring
    rw [← hzero fun i => ((z + N • b) i - 1).toNat, e]
    exact Finset.sum_congr rfl fun j _ => (h.alternatingCharacter_add_right _ _ ht).symm
  set f : (Multiplicative (I → ℤ) →* k) →₀ k := ∑ j, ∑ v : D.weightLattice.weylGroup,
    single (D.monodromyCharacter s (v.1 (y j))) ((LinearEquiv.det v.1 : ℤ) : k) with hf
  have hf0 : f = 0 := by
    refine linearIndependent_iff.1 (linearIndependent_monoidHom (Multiplicative (I → ℤ)) k) f ?_
    funext η
    simp only [hf, map_sum, linearCombination_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    rw [← ofAdd_toAdd η, ← hall η.toAdd]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.alternatingCharacter_comm, alternatingCharacter, finsum_eq_sum_of_fintype]
    simp only [monodromyCharacter_comm η.toAdd]
  refine Int.cast_injective (α := k) ?_
  rw [Int.cast_zero, ← show f χ = 0 by rw [hf0]; rfl, hf]
  simp only [Finsupp.finsetSum_apply, single_apply, Int.cast_sum, Int.cast_ite, Int.cast_zero]

/-- The affine maps carrying `x` to `y` are given by their linear parts. -/
theorem IsFiniteType.finsum_det_affine [Fintype D.weightLattice.weylGroup]
    (h : D.IsFiniteType) (l : ℕ) (x y : I → ℤ) :
    open scoped Classical in
    ∑ᶠ w : D.affineWeylGroup l, (if w.1 x = y then (LinearEquiv.det w.1.linear : ℤ) else 0) =
      ∑ v : D.weightLattice.weylGroup,
        if v.1 y - x ∈ D.affineTranslations l then (LinearEquiv.det v.1 : ℤ) else 0 := by
  classical
  have hfin := h.finite_setOf_affine_apply_mem (l := l) x (Set.finite_singleton y)
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun w hw => by
    by_contra hne
    exact hw (if_neg fun e => hne (hfin.mem_toFinset.2 e)), ← Finset.sum_filter,
      ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun w _ => (⟨w.1.linear, ((D.mem_affineWeylGroup_iff).1 w.2).1⟩ : D.weightLattice.weylGroup)⁻¹)
    (fun w hw => ?_) (fun w hw w' hw' e => ?_) (fun v hv => ?_) fun w hw => ?_
  · obtain ⟨hl, ht⟩ := (D.mem_affineWeylGroup_iff).1 w.2
    have hy : w.1 x = y := (Finset.mem_filter.1 hw).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Subgroup.coe_inv, ← hy, affineEquiv_apply_eq w.1 x, map_add, ← LinearEquiv.mul_apply,
      inv_mul_cancel, LinearEquiv.coe_one, id_eq, add_sub_cancel_left]
    exact D.map_mem_affineTranslations (inv_mem hl) ht
  · have hl : w.1.linear = w'.1.linear := congrArg Subtype.val (inv_injective e)
    have hx : w.1 x = w'.1 x :=
      (Finset.mem_filter.1 hw).2.trans (Finset.mem_filter.1 hw').2.symm
    have h0 : w.1 0 = w'.1 0 := by
      rwa [affineEquiv_apply_eq w.1 x, affineEquiv_apply_eq w'.1 x, hl, add_right_inj] at hx
    exact Subtype.ext (AffineEquiv.ext fun z => by
      rw [affineEquiv_apply_eq w.1 z, affineEquiv_apply_eq w'.1 z, hl, h0])
  · obtain ⟨-, ht⟩ := Finset.mem_filter.1 hv
    let w : D.affineWeylGroup l := ⟨(v.1⁻¹).toAffineEquiv *
        AffineEquiv.constVAdd ℤ (I → ℤ) (v.1 y - x),
      mul_mem (D.toAffineEquiv_mem_affineWeylGroup (inv_mem v.2))
        (D.constVAdd_mem_affineWeylGroup ht)⟩
    have hw : w.1 x = y := by
      show v.1⁻¹ ((v.1 y - x) + x) = y
      rw [sub_add_cancel, ← LinearEquiv.mul_apply, inv_mul_cancel]
      rfl
    refine ⟨w, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hw, hw⟩, Subtype.ext ?_⟩
    rw [Subgroup.coe_inv]
    exact inv_eq_iff_eq_inv.2 (LinearEquiv.ext fun _ => rfl)
  · rw [Subgroup.coe_inv, map_inv, Int.units_inv_eq_self]

end CartanDatum

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
  {V : Type} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]

/-- An endomorphism that is a scalar on each layer of a Weyl filtration, composed with `K_{2ρ}`,
has the sum of the scalars times the weighted sums of the Weyl modules at `ρ` as trace. -/
theorem trace_pivotalElement_mul_eq_sum (hD : D.IsFiniteType) (hs : s ^ D.weightDenominator = ζ)
    (hV : IsTypeOne D ζ V) {m : ℕ} {S : Fin (m + 1) → Submodule (LusztigSpecialisation D ζ) V}
    (h0 : S 0 = ⊥) (hm : S (Fin.last m) = ⊤) (n : Fin m → I → ℕ)
    (hS : ∀ j : Fin m, S j.castSucc ≤ S j.succ ∧
      Nonempty ((↥(S j.succ) ⧸ (S j.castSucc).submoduleOf (S j.succ))
        ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ (n j)))
    (z : Module.End k V) (a : Fin m → k)
    (hz : ∀ j : Fin m, ∀ x ∈ S j.succ, z x - a j • x ∈ S j.castSucc) :
    LinearMap.trace k V (Algebra.lsmul k k V (pivotalElement D ζ) * z) =
      ∑ j, a j * weightedCharacterSum D ζ (WeylModule D ζ (n j)) s D.weylVector := by
  classical
  set K : Module.End k V := Algebra.lsmul k k V (pivotalElement D ζ)
  -- a projection onto each step
  choose π hπ using fun j => LinearMap.exists_leftInverse_of_injective
    ((S j).restrictScalars k).subtype (Submodule.ker_subtype _)
  set P : Fin (m + 1) → Module.End k V := fun j => ((S j).restrictScalars k).subtype ∘ₗ π j with hP
  have hmem : ∀ j x, P j x ∈ S j := fun j x => (π j x).2
  have hfix : ∀ j, ∀ x ∈ S j, P j x = x := fun j x hx =>
    congrArg Subtype.val (LinearMap.congr_fun (hπ j) ⟨x, hx⟩)
  have hE : ∀ j, LinearMap.trace k V (K * P j) = D.characterEval s D.weylVector
      (formalCharacter D ζ (S j)) := fun j => by
    have : FiniteDimensional k (S j) :=
      Module.Finite.of_injective ((S j).subtype.restrictScalars k) Subtype.val_injective
    rw [← weightedCharacterSum_eq_characterEval,
      ← trace_pivotalElement_eq_weightedCharacterSum hD hs (hV.submodule (S j)),
      Module.End.mul_eq_comp, hP, ← LinearMap.comp_assoc,
      LinearMap.trace_comp_comm' (π j) (K ∘ₗ ((S j).restrictScalars k).subtype)]
    exact congrArg _ (LinearMap.ext fun x => Subtype.ext (hfix j _ ((S j).smul_mem _ x.2)))
  have hE' : ∀ j : Fin m, LinearMap.trace k V (K * P j.succ) =
      LinearMap.trace k V (K * P j.castSucc) +
        weightedCharacterSum D ζ (WeylModule D ζ (n j)) s D.weylVector := fun j => by
    obtain ⟨hle, ⟨e⟩⟩ := hS j
    have : FiniteDimensional k (S j.succ) :=
      Module.Finite.of_injective ((S j.succ).subtype.restrictScalars k) Subtype.val_injective
    have := finite_weylModule_of_isFiniteType (ζ := ζ) hD (n j)
    rw [hE, hE, weightedCharacterSum_eq_characterEval, ← map_add,
      formalCharacter_of_exact (hV.submodule (S j.succ))
        (f := Submodule.inclusion hle) (g := e.toLinearMap ∘ₗ Submodule.mkQ _)
        (Submodule.inclusion_injective hle) (e.surjective.comp (Submodule.mkQ_surjective _))
        fun y => ?_]
    refine (LinearEquiv.map_eq_zero_iff e).trans ((Submodule.Quotient.mk_eq_zero _).trans ?_)
    exact ⟨fun h => ⟨⟨_, h⟩, Subtype.ext rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩
  have key : ∀ j : Fin (m + 1), LinearMap.trace k V (K * z * P j) = ∑ i : Fin m,
      if i.castSucc < j then a i * weightedCharacterSum D ζ (WeylModule D ζ (n i)) s D.weylVector
      else 0 := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have hP0 : P 0 = 0 := LinearMap.ext fun x => by
        have := hmem 0 x
        rwa [h0, Submodule.mem_bot] at this
      simp [hP0]
    | succ j ih =>
      set f : Module.End k V := K * (z - a j • 1) * P j.succ with hf
      have hmove : LinearMap.trace k V f =
          LinearMap.trace k V (K * (z - a j • 1) * P j.castSucc) := by
        have h1 : f = P j.castSucc * f := LinearMap.ext fun x =>
          (hfix j.castSucc _ ((S j.castSucc).smul_mem _ (hz j _ (hmem j.succ x)))).symm
        have h2 : P j.succ * P j.castSucc = P j.castSucc := LinearMap.ext fun x =>
          hfix j.succ _ ((hS j).1 (hmem j.castSucc x))
        rw [h1, LinearMap.trace_mul_comm, hf, mul_assoc _ (P j.succ), h2]
      have hexp : ∀ Q : Module.End k V, LinearMap.trace k V (K * (z - a j • 1) * Q) =
          LinearMap.trace k V (K * z * Q) - a j * LinearMap.trace k V (K * Q) := fun Q => by
        rw [mul_sub, mul_smul_comm, mul_one, sub_mul, smul_mul_assoc, map_sub, map_smul,
          smul_eq_mul]
      rw [hf, hexp, hexp, hE' j, ih] at hmove
      have hsum : ∀ i : Fin m, (if i.castSucc < j.succ
          then a i * weightedCharacterSum D ζ (WeylModule D ζ (n i)) s D.weylVector else 0) =
          (if i.castSucc < j.castSucc
            then a i * weightedCharacterSum D ζ (WeylModule D ζ (n i)) s D.weylVector else 0) +
          if i = j then a j * weightedCharacterSum D ζ (WeylModule D ζ (n j)) s D.weylVector
          else 0 := fun i => by
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h, h.ne, h.le, Fin.castSucc_lt_succ_iff]
        · simp [Fin.castSucc_lt_succ_iff]
        · simp [h.ne', not_le.2 h, not_lt.2 h.le, Fin.castSucc_lt_succ_iff]
      rw [Finset.sum_congr rfl fun i _ => hsum i, Finset.sum_add_distrib,
        Finset.sum_ite_eq' _ j, if_pos (Finset.mem_univ j)]
      linear_combination hmove
  have h1 : P (Fin.last m) = 1 := LinearMap.ext fun x => hfix _ x (hm ▸ Submodule.mem_top)
  have := key (Fin.last m)
  simpa [h1, Fin.castSucc_lt_last] using this

variable {word : List I}

/-- An indecomposable negligible module with a Weyl filtration and a monodromy commuting with the
action: the alternating sums over the affine Weyl group of the multiplicities of its layers
vanish. -/
theorem finsum_weylMultiplicity_eq_zero_of_isNegligibleModule (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (hfin : IsOfFinOrder s) (hV : IsTypeOne D ζ V)
    (hW : HasWeylFiltration D ζ V) (hind : IsIndecomposableModule (LusztigSpecialisation D ζ) V)
    (hmono : HasCommutingMonodromy D ζ s V word)
    (hneg : IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) V)
    (c : I → ℤ) :
    (∑ᶠ w : D.affineWeylGroup (orderOf (ζ ^ D.symmetriserGcd)),
      (LinearEquiv.det w.1.linear : ℤ) *
        weylMultiplicity D ζ V (w.1 (c + D.weylVector) - D.weylVector)) = 0 := by
  classical
  have := hD.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  obtain ⟨m, S, h0, hm, hS⟩ := hW
  choose hle n hn using hS
  let y : Fin m → I → ℤ := fun j => (fun i => (n j i : ℤ)) + D.weylVector
  have htop : ∀ j, IsTopOfSubquotient D ζ V (S j.castSucc) (S j.succ) fun i => (n j i : ℤ) :=
    fun j => isTopOfSubquotient_of_equiv hD hV (hn j).some
  -- the values at the strictly dominant weights vanish
  have hzero : ∀ q : I → ℕ,
      ∑ j, D.alternatingCharacter s (y j) ((fun i => (q i : ℤ)) + D.weylVector) = 0 := by
    intro q
    have := finiteDimensional_weylModule (ζ := ζ) (n := q) hD
    obtain ⟨R, R', hR, hR', hcomm⟩ := hmono q
    set z₀ := partialTraceRight (((TensorProduct.comm k _ _).toLinearMap ∘ₗ R' ∘ₗ
        (TensorProduct.comm k _ _).toLinearMap ∘ₗ R :
          Module.End k (V ⊗[k] WeylModule D ζ q)) *
      LinearMap.lTensor _ (Algebra.lsmul k k _ (pivotalElement D ζ)))
    let z : Module.End (LusztigSpecialisation D ζ) V :=
      { toFun := z₀
        map_add' := map_add z₀
        map_smul' := fun a v => (LinearMap.congr_fun (commute_partialTraceRight_pivotal
          (isPivotalElement_pivotalElement hD) hcomm a).eq v).symm }
    set a : Fin m → k := fun j => weightedCharacterSum D ζ (WeylModule D ζ q) s (y j)
    have hlayer : ∀ j : Fin m, (∀ x ∈ S j.castSucc, z x ∈ S j.castSucc) →
        ∀ x ∈ S j.succ, z x - a j • x ∈ S j.castSucc := fun j hst x hx => by
      obtain ⟨e⟩ := hn j
      let φ : S j.succ →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ (n j) :=
        e.toLinearMap ∘ₗ Submodule.mkQ _
      have hφ : ∀ w : S j.succ, φ w = 0 ↔ (w : V) ∈ S j.castSucc := fun w =>
        (LinearEquiv.map_eq_zero_iff e).trans ((Submodule.Quotient.mk_eq_zero _).trans Iff.rfl)
      have : FiniteDimensional k (S j.succ) :=
        Module.Finite.of_injective ((S j.succ).subtype.restrictScalars k) Subtype.val_injective
      obtain ⟨u, hu, hue⟩ := (hV.submodule (S j.succ)).exists_preimage φ
        (e.surjective.comp (Submodule.mkQ_surjective _))
        (weylVector_mem_weightSpace (D := D) (ζ := ζ) (n := n j))
      obtain ⟨h, hh⟩ := WeylModule.mk_surjective (φ ⟨x, hx⟩)
      have hd : x - h • (u : V) ∈ S j.castSucc := (hφ (⟨x, hx⟩ - h • u)).1 (by
        rw [map_sub, map_smul, hue, ← hh, WeylModule.mk_eq_smul, sub_self])
      have hu' : z (u : V) - a j • (u : V) ∈ S j.castSucc :=
        partialTrace_monodromy_sub_mem hD hR hR' (S j.castSucc) (S j.succ)
          ((mem_weightSpace_submodule (S j.succ)).1 hu) u.2 (htop j).2
      have : z x - a j • x =
          z (x - h • (u : V)) - a j • (x - h • (u : V)) + h • (z (u : V) - a j • (u : V)) := by
        rw [map_sub, map_smul, smul_sub, smul_sub, smul_comm (a j) h]
        abel
      rw [this]
      exact add_mem (sub_mem (hst _ hd) (((S j.castSucc).restrictScalars k).smul_mem _ hd))
        ((S j.castSucc).smul_mem _ hu')
    have hstab : ∀ j : Fin (m + 1), ∀ x ∈ S j, z x ∈ S j := by
      intro j
      induction j using Fin.induction with
      | zero =>
        intro x hx
        rw [h0, Submodule.mem_bot] at hx ⊢
        rw [hx, map_zero]
      | succ j ih =>
        intro x hx
        have := add_mem (hle j (hlayer j ih x hx))
          (((S j.succ).restrictScalars k).smul_mem (a j) hx)
        rwa [sub_add_cancel] at this
    have htr := trace_pivotalElement_mul_eq_sum hD hs hV h0 hm n (fun j => ⟨hle j, hn j⟩)
      (z.restrictScalars k) a fun j => hlayer j (hstab _)
    have h2 := congrArg (· * D.alternatingCharacter s D.weylVector D.weylVector)
      (htr.symm.trans (hneg z))
    simp only [Finset.sum_mul, zero_mul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, weightedCharacterSum_mul_alternatingCharacter hD,
      hD.alternatingCharacter_comm D.weylVector, weightedCharacterSum_mul_alternatingCharacter hD]
  -- the coefficient of the character of `c + ρ`
  set x := c + D.weylVector with hx
  set T := D.affineTranslations (orderOf (ζ ^ D.symmetriserGcd))
  have hind' : ∀ i j, ∃ b, y j - y i = D.weightLattice.rootHom b := fun i j => by
    obtain ⟨u, hu, -, hu0⟩ := (htop i).1
    obtain ⟨u', hu', -, hu0'⟩ := (htop j).1
    obtain ⟨b, hb⟩ := exists_sub_eq_rootHom_of_isIndecomposableModule hV hind
      ((Submodule.ne_bot_iff _).2 ⟨u, hu, fun h => hu0 (h ▸ (S i.castSucc).zero_mem)⟩)
      ((Submodule.ne_bot_iff _).2 ⟨u', hu', fun h => hu0' (h ▸ (S j.castSucc).zero_mem)⟩)
    exact ⟨b, by rw [← hb]; simp only [y]; abel⟩
  have hcoset : ∀ j, ∀ v : D.weightLattice.weylGroup, v.1 (y j) - x ∈ T →
      ∃ b, y j - x = D.weightLattice.rootHom b := fun j v ht => by
    obtain ⟨⟨b, hb, -⟩, -⟩ := CartanDatum.exists_rootHom_eq_of_mem_affineTranslations ht
    obtain ⟨b', hb'⟩ := CartanDatum.exists_sub_apply_eq_rootHom v.2 (y j)
    exact ⟨b + b', by rw [map_add, ← hb, ← hb']; abel⟩
  have hsum : ∑ j, ∑ v : D.weightLattice.weylGroup,
      (if v.1 (y j) - x ∈ T then (LinearEquiv.det v.1 : ℤ) else 0) = 0 := by
    by_cases hc : ∃ j, ∃ b, y j - x = D.weightLattice.rootHom b
    · obtain ⟨i, b, hb⟩ := hc
      refine (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ =>
        if_congr ?_ rfl rfl).trans (hD.sum_det_eq_zero hfin y hzero (D.monodromyCharacter s x))
      obtain ⟨b', hb'⟩ := hind' i j
      obtain ⟨b'', hb''⟩ := CartanDatum.exists_sub_apply_eq_rootHom v.2 (y j)
      exact (hD.monodromyCharacter_eq_iff hs
        ⟨b + b' - b'', by
          rw [map_sub D.weightLattice.rootHom, map_add D.weightLattice.rootHom, ← hb, ← hb',
            ← hb'']; abel⟩).symm
    · exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ =>
        if_neg fun ht => hc ⟨j, hcoset j v ht⟩
  have hmult : ∀ w : D.affineWeylGroup (orderOf (ζ ^ D.symmetriserGcd)),
      (LinearEquiv.det w.1.linear : ℤ) * weylMultiplicity D ζ V (w.1 x - D.weylVector) =
        ∑ j, if w.1 x = y j then (LinearEquiv.det w.1.linear : ℤ) else 0 := fun w => by
    rw [weylMultiplicity_eq_card hD hV h0 hm n (fun j => ⟨hle j, hn j⟩), Nat.card_eq_fintype_card,
      Fintype.card_subtype, Finset.natCast_card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_ite, mul_one, mul_zero]
    refine if_congr ?_ rfl rfl
    simp only [y]
    exact ⟨fun e => by rw [e, sub_add_cancel], fun e => by rw [e, add_sub_cancel_right]⟩
  rw [finsum_congr hmult, finsum_sum_comm _ _ fun j _ => ?_]
  · exact (Finset.sum_congr rfl fun j _ => hD.finsum_det_affine _ x (y j)).trans hsum
  · refine (hD.finite_setOf_affine_apply_mem x (Set.finite_singleton (y j))).subset fun w hw => ?_
    by_contra hne
    exact hw (if_neg hne)

end LusztigSpecialisation

end Canon

end
