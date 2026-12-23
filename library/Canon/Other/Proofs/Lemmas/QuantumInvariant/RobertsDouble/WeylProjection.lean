import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.RootOfUnity
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Generation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.NaturalPowers

/-!
# Weyl modules in the tensor powers of the natural module

When `[1], …, [n]` are non-zero the Jones–Wenzl idempotent on `n` strands acts on the `n`-th
tensor power of the natural module as a projection onto a copy of the Weyl module of weight `n`.

## Main results

* `Canon.NaturalPowers.exists_weylProjection`
-/

noncomputable section

open CategoryTheory MonoidalCategory Module Polynomial
open scoped TensorProduct

namespace Canon.NaturalPowers

open LusztigSpecialisation NaturalModule PlanarMatching
open CartanDatum (typeA)

variable {k : Type} [Field k] [CharZero k] {ζ : kˣ}

attribute [local instance] naturalModule naturalScalarTower

omit [CharZero k] in
/-- The Chebyshev values at the loop value are signed quantum integers. -/
theorem chebyshev_loop (j : ℕ) :
    (Chebyshev.S k j).eval (loop ζ) = (-1) ^ j * qNat ζ (j + 1) := by
  rw [loop_eq, chebyshevS_eval_neg_eq_qInt, qInt_natCast]

omit [CharZero k] in
/-- The Chebyshev values that Wenzl's recursion inverts do not vanish. -/
theorem chebyshev_loop_ne_zero {n : ℕ} (hn : ∀ m < n, qNat ζ (m + 1) ≠ 0) :
    ∀ j : ℕ, 1 ≤ j → j < n → (Chebyshev.S k j).eval (loop ζ) ≠ 0 := fun j _ hj => by
  rw [chebyshev_loop]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (hn j hj)

/-- The weight of a pure tensor of basis vectors. -/
theorem powerBasis_mem_weightSpace : ∀ (n : ℕ) (s : Fin n → Fin 2),
    powerBasis ζ n s ∈ weightSpace (typeA 1) ζ (power ζ n).obj
      fun _ => ∑ i, (1 - 2 * ((s i : ℕ) : ℤ))
  | 0, s => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact mem_weightSpace_zero_of_counit fun a => rfl
  | n + 1, s => by
    obtain ⟨t, a, rfl⟩ : ∃ t a, s = Fin.snoc t a :=
      ⟨Fin.init s, s (Fin.last n), (Fin.snoc_init_self s).symm⟩
    have ha : (Pi.single a 1 : Fin 2 → k) ∈ weightSpace (typeA 1) ζ (naturalModuleObject ζ)
        fun _ => 1 - 2 * ((a : ℕ) : ℤ) := by
      fin_cases a
      · have e : (Pi.single 0 1 : Fin 2 → k) = vPos := by funext j; fin_cases j <;> simp [vPos]
        simp only [Fin.zero_eta, e]
        show (vPos : Fin 2 → k) ∈ weightSpace (typeA 1) ζ (Fin 2 → k) _
        convert vPos_mem ζ using 2
        funext j
        fin_cases j
        simp
      · have e : (Pi.single 1 1 : Fin 2 → k) = vNeg := by funext j; fin_cases j <;> simp [vNeg]
        simp only [Fin.mk_one, e]
        show (vNeg : Fin 2 → k) ∈ weightSpace (typeA 1) ζ (Fin 2 → k) _
        convert vNeg_mem ζ using 2
        funext j
        fin_cases j
        simp
    have h := tmul_mem_weightSpace (powerBasis_mem_weightSpace n t) ha
    rw [powerBasis_snoc]
    have hμ : ((fun _ => ∑ i, (1 - 2 * (((Fin.snoc t a : Fin (n + 1) → Fin 2) i : ℕ) : ℤ))) :
        Fin 1 → ℤ) = (fun _ => ∑ i, (1 - 2 * ((t i : ℕ) : ℤ))) + fun _ => 1 - 2 *
            ((a : ℕ) : ℤ) := by
      funext j
      simp [Fin.sum_univ_castSucc]
      ring
    rw [hμ]
    exact h

/-- The first basis vector has weight `n` and is killed by the raising divided powers. -/
theorem top_isHighest (n : ℕ) :
    powerBasis ζ n 0 ∈ weightSpace (typeA 1) ζ (power ζ n).obj (fun _ => (n : ℤ)) ∧
      ∀ r, r ≠ 0 → ofForm (typeA 1) ζ (lusztigForm.dividedE (typeA 1) 0 r) •
        powerBasis ζ n 0 = 0 := by
  have h := powerBasis_mem_weightSpace (ζ := ζ) n 0
  simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  refine ⟨h, fun r hr => ?_⟩
  have hE := dividedE_smul_mem_weightSpace (0 : Fin 1) h r
  have hmem := mem_span_inter_weightSpace (X := Set.range (powerBasis ζ n))
    (fun x hx => by
      obtain ⟨s, rfl⟩ := hx
      exact ⟨_, powerBasis_mem_weightSpace n s⟩) (powerBasis ζ n).span_eq hE
  rw [Set.eq_empty_of_forall_notMem (s := Set.range (powerBasis ζ n) ∩ _) ?_,
    Submodule.span_empty, Submodule.mem_bot] at hmem
  · exact hmem
  · rintro _ ⟨⟨s, rfl⟩, hx⟩
    refine (powerBasis ζ n).ne_zero s (Submodule.disjoint_def.1
      ((iSupIndep_weightSpace (D := typeA 1) (ζ := ζ)
        (V := (power ζ n).obj)).pairwiseDisjoint fun e => ?_) _
      (powerBasis_mem_weightSpace n s) hx)
    have e0 := congrFun e 0
    have hle : ∑ i, (1 - 2 * ((s i : ℕ) : ℤ)) ≤ ∑ _i : Fin n, (1 : ℤ) :=
      Finset.sum_le_sum fun i _ => by omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hle
    omega

/-- An endomorphism with identity coefficient one fixes the first basis vector. -/
theorem powerHom_apply_top {n : ℕ} (x : TemperleyLieb (loop ζ) n) :
    linMap ζ (powerHom ζ x.asHom) (powerBasis ζ n 0) = TL.idCoeff x • powerBasis ζ n 0 := by
  classical
  have key : ∀ t, TL.weightMap (cupForm ζ) (capForm ζ) x.asHom 0 t =
      TL.idCoeff x * if (0 : Fin n → Fin 2) = t then 1 else 0 := by
    intro t
    refine LinearMap.congr_fun
      (f := ((LinearMap.proj t).comp (LinearMap.proj (0 : Fin n → Fin 2))).comp
        (TL.weightMap (cupForm ζ) (capForm ζ) (n := n) (m := n)))
      (g := (TL.idCoeff (δ := loop ζ) (n := n)).smulRight
        (if (0 : Fin n → Fin 2) = t then (1 : k) else 0))
      (TL.linearMap_ext_diagram fun D => ?_) x
    show TL.weightMap (cupForm ζ) (capForm ζ) (TL.diagram (loop ζ) D) 0 t = _
    rw [TL.weightMap_diagram, LinearMap.smulRight_apply, TL.idCoeff_diagram]
    by_cases hD : D = PlanarMatching.id n
    · subst hD
      simp [weightMatrix_id, Matrix.one_apply]
    · rw [if_neg hD, zero_smul]
      obtain ⟨i, i', hi, hD'⟩ := D.exists_adjacent_of_ne_id hD
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨E, rfl⟩ := D.exists_eq_insertCap ⟨i, by omega⟩ (by
        rw [show (⟨i, _⟩ : Fin (m + 1)).castSucc = i from Fin.ext rfl,
          show (⟨i, _⟩ : Fin (m + 1)).succ = i' from Fin.ext hi.symm, hD'])
      rw [weightMatrix_insertCap]
      simp [capForm]
  rw [linMap_powerBasis, powerMatrix_powerHom]
  simp only [key, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq Finset.univ, if_pos (Finset.mem_univ _)]

/-- The colourings with the zeros first. -/
def sortedWord (n j : ℕ) : Fin n → Fin 2 := fun i => if (i : ℕ) < j then 0 else 1

/-- A colouring has a descent or has the zeros first. -/
theorem exists_descent_or_eq_sortedWord {m : ℕ} (s : Fin (m + 2) → Fin 2) :
    (∃ i : Fin (m + 1), s i.castSucc = 1 ∧ s i.succ = 0) ∨
      ∃ j : Fin (m + 3), s = sortedWord (m + 2) j := by
  by_cases h : ∃ i : Fin (m + 1), s i.castSucc = 1 ∧ s i.succ = 0
  · exact Or.inl h
  refine Or.inr ?_
  have hmono : Monotone s := Fin.monotone_iff_le_succ.2 fun i => by
    by_contra hc
    exact h ⟨i, by omega, by omega⟩
  classical
  let S := Finset.univ.filter fun i => s i = 0
  refine ⟨⟨S.card, Nat.lt_succ_of_le (S.card_le_univ.trans (by simp))⟩, funext fun i => ?_⟩
  simp only [sortedWord]
  split_ifs with hi
  · by_contra h0
    have hsub : S ⊆ Finset.Iio i := fun l hl => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      rw [Finset.mem_Iio]
      by_contra hle
      have := hmono (not_lt.1 hle)
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · by_contra h1
    have hsub : Finset.Iic i ⊆ S := fun l hl => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hmono (Finset.mem_Iic.1 hl)
      omega
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

/-- The coordinates of a value of a morphism between tensor powers. -/
theorem repr_linMap {n m : ℕ} (f : power ζ n ⟶ power ζ m) (v : (power ζ n).obj)
    (t : Fin m → Fin 2) :
    (powerBasis ζ m).repr (linMap ζ f v) t =
      ∑ s, (powerBasis ζ n).repr v s * powerMatrix ζ f s t := by
  conv_lhs => rw [← (powerBasis ζ n).sum_repr v]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, powerMatrix, Matrix.transpose_apply, LinearMap.toMatrix_apply]

/-- Vectors killed by every cap form a space of dimension at most `n + 1`. -/
theorem finrank_le_of_capAt_eq_zero {m : ℕ} (P : Submodule k (power ζ (m + 2)).obj)
    (hP : ∀ v ∈ P, ∀ i : Fin (m + 1),
      linMap ζ (powerHom ζ (TL.diagram (loop ζ) (capAt i))) v = 0) :
    finrank k P ≤ m + 3 := by
  classical
  let b := powerBasis ζ (m + 2)
  let F : P →ₗ[k] (Fin (m + 3) → k) :=
    (LinearMap.pi fun j : Fin (m + 3) => b.coord (sortedWord (m + 2) j)).comp P.subtype
  suffices hF : Function.Injective F by
    simpa using LinearMap.finrank_le_finrank_of_injective hF
  refine (injective_iff_map_eq_zero F).2 fun v hv => ?_
  suffices ∀ N, ∀ s : Fin (m + 2) → Fin 2,
      ∑ i : Fin (m + 2), (m + 2 - (i : ℕ)) * (s i : ℕ) = N →
      b.repr v.1 s = 0 from
    Subtype.ext (b.ext_elem fun s => by simpa using this _ s rfl)
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s hs
    rcases exists_descent_or_eq_sortedWord s with ⟨i, h1, h0⟩ | ⟨j, rfl⟩
    swap
    · exact congrFun hv j
    have e0 : skipEquiv i (Sum.inl 0) = i.castSucc := Fin.ext (by simp)
    have e1 : skipEquiv i (Sum.inl 1) = i.succ := Fin.ext (by simp)
    set r : Fin m → Fin 2 := fun z => s (skipEquiv i (Sum.inr z)) with hr
    have hs' : insertColours i 1 0 r = s := by
      conv_rhs => rw [← insertColours_self i s, e0, e1, h1, h0]
    have hz := congrArg (fun w => (powerBasis ζ m).repr w r) (hP v.1 v.2 i)
    simp only [repr_linMap, powerMatrix_powerHom, TL.weightMap_diagram, map_zero,
      Finsupp.zero_apply] at hz
    have hentry : ∀ a c (t : Fin m → Fin 2),
        weightMatrix (cupForm ζ) (capForm ζ) (capAt i) (insertColours i a c t) r =
          capForm ζ a c * if t = r then 1 else 0 := fun a c t => by
      rw [capAt, weightMatrix_insertCap, weightMatrix_id, Matrix.one_apply]
      simp [insertColours_skip]
    rw [sum_insertColours i] at hz
    simp only [hentry, Fin.sum_univ_two, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at hz
    rw [hs'] at hz
    have hswap : b.repr v.1 (insertColours i 0 1 r) = 0 := by
      refine ih _ ?_ _ rfl
      rw [← hs, ← hs', ← (skipEquiv i).sum_comp, ← (skipEquiv i).sum_comp, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      simp only [insertColours_skip, Fin.sum_univ_two, skipEquiv_inl, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
      omega
    simpa [capForm, b, hswap] using hz

/-- An endomorphism killed by every hook has range of dimension at most `n + 1`. -/
theorem finrank_range_le {n : ℕ} (x : TemperleyLieb (loop ζ) n) (hJ : TL.IsJonesWenzl x) :
    finrank k (linMap ζ (powerHom ζ x.asHom)).range ≤ n + 1 := by
  match n, x, hJ with
  | 0, x, _ =>
    exact (Submodule.finrank_le _).trans (by rw [finrank_eq_card_basis (powerBasis ζ 0)]; simp)
  | 1, x, _ =>
    exact (Submodule.finrank_le _).trans (by rw [finrank_eq_card_basis (powerBasis ζ 1)]; simp)
  | m + 2, x, hJ =>
    refine finrank_le_of_capAt_eq_zero _ ?_
    rintro _ ⟨y, rfl⟩ i
    show linMap ζ (powerHom ζ x.asHom ≫ powerHom ζ _) y = 0
    rw [← powerHom_comp, TL.comp_capAt_eq_zero (fun i => hJ.e_mul i), map_zero]
    rfl

/-- A Weyl module is a direct summand of the tensor power of its weight, cut out by the
Jones–Wenzl idempotent. -/
theorem exists_weylProjection {n : ℕ} (hn : ∀ m < n, qNat ζ (m + 1) ≠ 0)
    (W : RankOneTilting ζ) (hW : W.obj = rankOneWeyl ζ n) :
    ∃ (i : W ⟶ power ζ n) (p : power ζ n ⟶ W),
      i ≫ p = 𝟙 W ∧ p ≫ i = powerHom ζ (TL.jonesWenzl (loop ζ) n).asHom := by
  obtain ⟨X, hX⟩ := W
  obtain rfl : X = rankOneWeyl ζ n := hW
  have hJ := TL.isJonesWenzl_jonesWenzl_of_le (chebyshev_loop_ne_zero hn) le_rfl
  set e := powerHom ζ (TL.jonesWenzl (loop ζ) n).asHom
  have hee : e ≫ e = e := by
    rw [← powerHom_comp]
    exact congrArg _ hJ.isIdempotentElem
  obtain ⟨htop, hE⟩ := top_isHighest (ζ := ζ) n
  have hle : ∀ μ : Fin 1 → ℤ, weightSpace (typeA 1) ζ (rankOneWeyl ζ n) μ ≠ ⊥ → μ 0 ≤ n := by
    intro μ hμ
    by_contra hlt
    refine hμ ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    have hmem := mem_span_inter_weightSpace (X := Set.range (rankOneBasis ζ n))
      (fun y hy => by
        obtain ⟨r, rfl⟩ := hy
        rw [rankOneBasis_apply]
        exact ⟨_, dividedF_smul_mem_weightSpace (0 : Fin 1) (rankOneTop_mem n) r⟩)
      (rankOneBasis ζ n).span_eq hx
    rw [Set.eq_empty_of_forall_notMem (s := Set.range (rankOneBasis ζ n) ∩ _) ?_,
      Submodule.span_empty, Submodule.mem_bot] at hmem
    · exact hmem
    rintro _ ⟨⟨r, rfl⟩, hy⟩
    have hr : rankOneBasis ζ n r ∈ weightSpace (typeA 1) ζ (rankOneWeyl ζ n)
        fun _ => (n : ℤ) - 2 * (r : ℕ) := by
      rw [rankOneBasis_apply]
      exact dividedF_smul_mem_weightSpace (0 : Fin 1) (rankOneTop_mem n) r
    refine (rankOneBasis ζ n).ne_zero r (Submodule.disjoint_def.1
      ((iSupIndep_weightSpace (D := typeA 1) (ζ := ζ)
        (V := rankOneWeyl ζ n)).pairwiseDisjoint fun e => hlt ?_) _ hr hy)
    have e0 := congrFun e 0
    omega
  obtain ⟨f, hf⟩ := exists_hom_of_highest (hasWeylFiltration_rankOneWeyl n)
    (isTypeOne_rankOneWeyl n) (power ζ n).property (rankOneTop_mem n) (rankOneTop_ne_zero n)
    hle htop hE
  have hfix : ∀ x, linMap ζ e (f x) = f x := by
    have : (moduleMap e.hom).comp f = f := by
      refine rankOneWeyl_linearMap_ext ?_
      show linMap ζ e (f (rankOneTop ζ n)) = _
      rw [hf, powerHom_apply_top, hJ.idCoeff_eq_one, one_smul]
    exact fun x => LinearMap.congr_fun this x
  have hinj : Function.Injective f :=
    injective_of_apply_rankOneTop_ne_zero hn f (by rw [hf]; exact (powerBasis ζ n).ne_zero 0)
  have hsub : (f.restrictScalars k).range ≤ (linMap ζ e).range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, hfix x⟩
  have hdim : finrank k (linMap ζ e).range ≤ n + 1 := finrank_range_le _ hJ
  have heq : (f.restrictScalars k).range = (linMap ζ e).range := by
    refine Submodule.eq_of_le_of_finrank_le hsub ?_
    rw [LinearMap.finrank_range_of_inj (f := f.restrictScalars k) hinj, finrank_eq_card_basis
        (rankOneBasis ζ n),
      Fintype.card_fin]
    exact hdim
  have hmem : ∀ v, ∃ x, f x = linMap ζ e v := fun v => by
    have h : linMap ζ e v ∈ (f.restrictScalars k).range := heq ▸ LinearMap.mem_range_self _ v
    exact h
  choose g hg using hmem
  let G : (power ζ n).obj →ₗ[RankOneAlgebra ζ] rankOneWeyl ζ n :=
    { toFun := g
      map_add' := fun v w => hinj (by rw [map_add, hg, hg, hg, map_add])
      map_smul' := fun a v => hinj (by
        rw [map_smul, hg, hg]
        exact (moduleMap e.hom).map_smul a v) }
  refine ⟨ObjectProperty.homMk (ofModuleMap f), ObjectProperty.homMk (ofModuleMap G),
    ObjectProperty.hom_ext _ (moduleMap_injective (LinearMap.ext fun x => hinj ?_)),
    tilting_hom_ext ζ fun v => hg v⟩
  show f (g (f x)) = f x
  rw [hg, hfix]

end Canon.NaturalPowers

end
