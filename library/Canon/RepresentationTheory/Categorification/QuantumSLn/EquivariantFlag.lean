import Canon.RepresentationTheory.Categorification.QuantumSLn.FlagTwoCategory

open MvPolynomial CategoryTheory
open scoped TensorProduct

noncomputable section

namespace NStepFlag

variable {r : ℕ}

/-- The ideal of `H^G_k`: the variables `x(k)_{j,α}`, `α > k_j - k_{j-1}` (no Whitney relation);
`⊤` off dimension sequences.
See more: Khovanov–Lauda III, §6.3.1, unnumbered (eq. 6.26-6.27).
Catalogue: qt-con-the-h-g-i-k-h-k-g-bimodule-structure-on-h-k-g-i-via-equivari. -/
def eqRelations (k : DimSeq r) : Ideal (MvPolynomial (Fin (r + 1) × ℕ) ℚ) :=
  if IsValid k then Ideal.span {p | ∃ j a, blockSize k j ≤ a ∧ p = X (j, a)} else ⊤

/-- The ring `H^G_k ≅ ⊗_j H*_{GL(k_j - k_{j-1})}(pt; ℚ)`, the zero ring unless `k` is a dimension
sequence.
See more: Khovanov–Lauda III, §6.3.1, unnumbered (eq. 6.26-6.27).
Catalogue: qt-con-the-h-g-i-k-h-k-g-bimodule-structure-on-h-k-g-i-via-equivari. -/
abbrev EqCohomology (k : DimSeq r) : Type := MvPolynomial (Fin (r + 1) × ℕ) ℚ ⧸ eqRelations k

/-- `H^G_o` for `o` a sequence or `∅`.
See more: Khovanov–Lauda III, §6.3.1, unnumbered (eq. 6.26-6.27).
Catalogue: qt-con-the-h-g-i-k-h-k-g-bimodule-structure-on-h-k-g-i-via-equivari. -/
abbrev EqRingOf (o : Option (DimSeq r)) : Type := EqCohomology (o.getD emptySeq)

/-- The generator `x(k)_{j,α}` of `H^G_k`; `x(k)_{j,0} = 1`.
See more: Khovanov–Lauda III, §6.3.1, unnumbered (eq. 6.26-6.27).
Catalogue: qt-con-the-h-g-i-k-h-k-g-bimodule-structure-on-h-k-g-i-via-equivari. -/
def eqGen (k : DimSeq r) (j : Fin (r + 1)) (α : ℕ) : EqCohomology k :=
  if α = 0 then 1 else Ideal.Quotient.mk _ (X (j, α - 1))

/-- The equivariant pullback `H^G_k → H^G_K` forgetting step `c + 1` of `Fl(K)` (the Whitney
formula on the merged blocks `c`, `c + 1`).
See more: Khovanov–Lauda III, §6.3.1, unnumbered (eq. 6.26-6.27).
Catalogue: qt-con-the-h-g-i-k-h-k-g-bimodule-structure-on-h-k-g-i-via-equivari. -/
def eqForget (K : DimSeq (r + 1)) (c : Fin (r + 1)) (k : DimSeq r)
    (hk : IsValid K → ∀ j, k j = K (c.succ.castSucc.succAbove j)) :
    EqCohomology k →+* EqCohomology K :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (aeval (forgetVar K c)).toRingHom)
    fun p hp => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    by_cases hK : IsValid K
    swap
    · rw [eqRelations, if_neg hK]; exact Submodule.mem_top
    have hv : ∀ {n : ℕ} (q : Fin (n + 1)) (x : Fin n), ((q.succAbove x : Fin (n + 1)) : ℕ) =
        if (x : ℕ) < q then (x : ℕ) else (x : ℕ) + 1 := fun q x => by
      unfold Fin.succAbove
      split_ifs <;> simp_all only [Fin.castSucc_succ, and_imp, implies_true, forall_const,
        Fin.lt_def, Fin.val_castSucc, not_true_eq_false, not_false_eq_true, not_lt, Fin.val_succ]
    have hk' := hk hK
    have hz : c.succ.castSucc.succAbove 0 = 0 := Fin.ext (by
      simp only [Fin.castSucc_succ, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Fin.succAbove_ne_zero_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod])
    have hmono : Monotone K := Fin.monotone_iff_le_succ.2 hK.2
    have hkv : IsValid k := by
      refine ⟨by rw [hk' 0, hz]; exact hK.1, fun j => ?_⟩
      rw [hk', hk']
      exact hmono ((Fin.strictMono_succAbove _).monotone Fin.castSucc_lt_succ.le)
    rw [eqRelations, if_pos hkv] at hp
    rw [eqRelations, if_pos hK]
    have hs : ∀ j, j ≠ c → blockSize K (c.castSucc.succAbove j) = blockSize k j :=
      fun j hj => by
      have := Fin.val_ne_of_ne hj
      have a1 : c.succ.castSucc.succAbove j.succ = (c.castSucc.succAbove j).succ :=
        Fin.ext (by simp only [hv, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
      have a2 : c.succ.castSucc.succAbove j.castSucc = (c.castSucc.succAbove j).castSucc :=
        Fin.ext (by simp only [hv, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
      simp only [blockSize, hk', a1, a2]
    have hm : blockSize k c = blockSize K c.castSucc + blockSize K c.succ := by
      have h1 := hK.2 c.castSucc
      have h2 := hK.2 c.succ
      have e1 : c.succ.castSucc.succAbove c.succ = c.succ.succ :=
        Fin.ext (by simp only [hv, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
      have e2 : c.succ.castSucc.succAbove c.castSucc = c.castSucc.castSucc :=
        Fin.ext (by simp only [hv, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
      have e3 : c.castSucc.succ = c.succ.castSucc := Fin.ext (by
        simp only [Fin.val_succ, Fin.val_castSucc, Fin.castSucc_succ])
      simp only [blockSize, hk', e1, e2, e3] at h1 h2 ⊢
      omega
    have hdeg : ∀ b, (blockChern K b).natDegree ≤ blockSize K b := fun b =>
      Polynomial.natDegree_add_le_of_degree_le (by simp only [Polynomial.natDegree_one, zero_le])
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
            (Nat.succ_le_of_lt (Finset.mem_range.1 ha)))
    refine Ideal.mem_comap.1 ((Ideal.span_le.2 ?_ :
      _ ≤ Ideal.comap (aeval (forgetVar K c)).toRingHom _) hp)
    rintro _ ⟨j, a, hja, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
      forgetVar]
    split_ifs with hj
    · have hjc : j = c := hj
      rw [hjc] at hja
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_mul_le.trans_lt
        (by have := hdeg c.castSucc; have := hdeg c.succ; omega))]
      exact zero_mem _
    · exact Ideal.subset_span ⟨_, a, by rw [hs j hj]; exact hja, rfl⟩

/-- The two-step bimodule `H^{G,s}_o`: for `s = +i` the ring `H^G_{k^{+i}} = H_k^{G,+i}`, `k = o`,
an `(H^G_{+ik}, H^G_k)`-bimodule through the equivariant forgetful inclusions; for `s = -i` the
ring `H^G_{(-ik)^{+i}}` as an `(H^G_{-ik}, H^G_k)`-bimodule with the sides exchanged; zero when
`s o = ∅`.
See more: Khovanov–Lauda III, §6.3.1, unnumbered (eq. 6.26-6.27).
Catalogue: qt-con-the-h-g-i-k-h-k-g-bimodule-structure-on-h-k-g-i-via-equivari. -/
def eqTwoStep (s : ℤˣ × Fin r) (o : Option (DimSeq r)) :
    Σ R : CommRingCat.{0}, (EqRingOf (signedStep s o) →+* R) × (EqRingOf o →+* R) :=
  have hv : ∀ (q : Fin (r + 3)) (x : Fin (r + 2)), ((q.succAbove x : Fin (r + 3)) : ℕ) =
      if (x : ℕ) < q then (x : ℕ) else (x : ℕ) + 1 := fun q x => by
    unfold Fin.succAbove
    split_ifs <;> simp_all only [Fin.lt_def, Fin.val_castSucc, not_true_eq_false,
      not_false_eq_true, not_lt, Fin.val_succ]
  have hval : ∀ (k : DimSeq r) (i : Fin r) (u : Fin (r + 3)) (j : Fin (r + 2)),
      (j : ℕ) = (if (u : ℕ) ≤ i + 1 then (u : ℕ) else u - 1) →
        plusSeq k i u = k j + if (u : ℕ) = i + 2 then 1 else 0 := fun k i u j h => by
    simp only [plusSeq]; congr 2; exact Fin.ext h.symm
  have hA : ∀ (k : DimSeq r) (i : Fin r) j,
      k j = plusSeq k i (i.succ.succ.castSucc.succAbove j) := fun k i j => by
    have hu := hv i.succ.succ.castSucc j
    simp only [Fin.val_succ, Fin.val_castSucc] at hu
    rw [hval k i _ j (by rw [hu]; split_ifs <;> omega), hu, if_neg (by split_ifs <;> omega),
      add_zero]
  have hB : ∀ (k : DimSeq r) (i : Fin r) j, Function.update k i.succ.castSucc
      (k i.succ.castSucc + 1) j = plusSeq k i (i.castSucc.succ.castSucc.succAbove j) :=
    fun k i j => by
    have hu := hv i.castSucc.succ.castSucc j
    simp only [Fin.val_succ, Fin.val_castSucc] at hu
    by_cases hj : j = i.succ.castSucc
    · subst hj
      rw [hval k i _ i.succ.castSucc (by
          rw [hu]; simp only [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega),
        hu, Function.update_self]
      simp only [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
    · have hj' := Fin.val_ne_of_ne hj
      simp only [Fin.val_succ, Fin.val_castSucc] at hj'
      rw [hval k i _ j (by rw [hu]; split_ifs <;> omega), hu, Function.update_of_ne hj,
        if_neg (by split_ifs <;> omega), add_zero]
  have hN : ∀ (i : Fin r), ¬ IsValid (plusSeq emptySeq i) := fun i h => by
    simpa only [plusSeq, emptySeq, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.right_eq_add,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, add_zero,
      one_ne_zero] using h.1
  ⟨CommRingCat.of (EqCohomology (plusSeq ((if s.1 = 1 then o else signedStep s o).getD
      emptySeq) s.2)),
    if h : s.1 = 1 then
      (eqForget _ s.2.castSucc _ fun hK j => by
        rw [if_pos h] at hK ⊢
        rcases o with _ | k
        · exact absurd hK (hN s.2)
        · have hc := hK.2 s.2.succ.succ
          simp only [Option.getD_some] at hc ⊢
          rw [hval k s.2 s.2.succ.succ.castSucc s.2.succ.castSucc (by
              simp only [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega),
            hval k s.2 s.2.succ.succ.succ s.2.succ.succ (by
              simp only [Fin.val_succ]; split_ifs <;> omega)] at hc
          simp only [signedStep, Option.bind_some, h, ↓reduceIte]
          rw [if_pos (by
              simp only [Fin.val_succ, Fin.val_castSucc] at hc; split_ifs at hc <;> omega),
            Option.getD_some]
          exact hB k s.2 j,
        eqForget _ s.2.succ _ fun _ j => by rw [if_pos h]; exact hA _ s.2 j)
    else
      (eqForget _ s.2.succ _ fun _ j => by rw [if_neg h]; exact hA _ s.2 j,
        eqForget _ s.2.castSucc _ fun hK j => by
          rw [if_neg h] at hK ⊢
          rcases o with _ | k
          · exact absurd hK (hN s.2)
          · by_cases hc : k s.2.castSucc.castSucc < k s.2.succ.castSucc
            · simp only [signedStep, Option.bind_some, h, ↓reduceIte, hc, Option.getD_some]
              rw [← hB]
              simp only [Function.update_self, Function.update_idem]
              rw [Nat.sub_add_cancel (by omega), Function.update_eq_self]
            · simp only [signedStep, Option.bind_some, h, ↓reduceIte, hc,
                Option.getD_none] at hK
              exact absurd hK (hN s.2))⟩

/-- The `(H^G_{ik}, H^G_k)`-bimodule `H^{G,i}_k = H^{G,s₁}_{s₂⋯s_m k} ⊗ ⋯ ⊗ H^{G,s_m}_k`;
`H^G_k` for the empty word.
See more: Khovanov–Lauda III, Definition 6.10.
Catalogue: qt-def-the-additive-k-linear-2-category-eqflagn-the-equivariant-ana. -/
def eqIterated (k : DimSeq r) : (i : QuantumGroup.SignedSequence (Fin r)) →
    Σ R : CommRingCat.{0}, (EqRingOf (signedAction i k) →+* R) × (EqCohomology k →+* R)
  | [] => ⟨CommRingCat.of (EqCohomology k), RingHom.id _, RingHom.id _⟩
  | [s] => eqTwoStep s (some k)
  | s :: s' :: t =>
    letI := (eqTwoStep s (signedAction (s' :: t) k)).2.2.toAlgebra
    letI := (eqIterated k (s' :: t)).2.1.toAlgebra
    ⟨CommRingCat.of ((eqTwoStep s (signedAction (s' :: t) k)).1 ⊗[EqRingOf
        (signedAction (s' :: t) k)] (eqIterated k (s' :: t)).1),
      Algebra.TensorProduct.includeLeftRingHom.comp (eqTwoStep s (signedAction (s' :: t) k)).2.1,
      (Algebra.TensorProduct.includeRight (R := EqRingOf (signedAction (s' :: t) k))
        (A := (eqTwoStep s (signedAction (s' :: t) k)).1)).toRingHom.comp
          (eqIterated k (s' :: t)).2.2⟩

/-- The degree-`d` part of `H^G_k`, `deg x(k)_{j,α} = 2α`.
See more: Khovanov–Lauda III, Definition 6.10.
Catalogue: qt-def-the-additive-k-linear-2-category-eqflagn-the-equivariant-ana. -/
def eqCohomDeg {m : ℕ} (k : DimSeq m) (d : ℤ) : AddSubgroup (EqCohomology k) :=
  (weightedHomogeneousSubmodule ℚ cohomWeight d).toAddSubgroup.map
    (Ideal.Quotient.mk (eqRelations k)).toAddMonoidHom

/-- The degree-`d` part of `H^{G,i}_k`: for a tensor product, spanned by `a ⊗ b`,
`deg a + deg b = d`.
See more: Khovanov–Lauda III, Definition 6.10.
Catalogue: qt-def-the-additive-k-linear-2-category-eqflagn-the-equivariant-ana. -/
def eqIteratedDeg (k : DimSeq r) :
    (i : QuantumGroup.SignedSequence (Fin r)) → ℤ → AddSubgroup (eqIterated k i).1
  | [], d => eqCohomDeg k d
  | [s], d => eqCohomDeg (plusSeq ((if s.1 = 1 then some k else signedStep s (some k)).getD
      emptySeq) s.2) d
  | s :: s' :: t, d =>
    letI := (eqTwoStep s (signedAction (s' :: t) k)).2.2.toAlgebra
    letI := (eqIterated k (s' :: t)).2.1.toAlgebra
    AddSubgroup.closure {x | ∃ (a : (eqTwoStep s (signedAction (s' :: t) k)).1)
      (b : (eqIterated k (s' :: t)).1) (p : ℤ), a ∈ eqCohomDeg (plusSeq ((if s.1 = 1 then
        signedAction (s' :: t) k else signedStep s (signedAction (s' :: t) k)).getD emptySeq)
          s.2) p ∧ b ∈ eqIteratedDeg k (s' :: t) (d - p) ∧
      a ⊗ₜ[EqRingOf (signedAction (s' :: t) k)] b = x}

/-- `f : H^{G,i}_k → H^{G,i'}_k` is a bimodule map: it commutes with both ring actions.
See more: Khovanov–Lauda III, Definition 6.10.
Catalogue: qt-def-the-additive-k-linear-2-category-eqflagn-the-equivariant-ana. -/
def IsEqBimodHom (k : DimSeq r) {i i' : QuantumGroup.SignedSequence (Fin r)}
    (f : (eqIterated k i).1 →+ (eqIterated k i').1) : Prop :=
  (∀ (a : MvPolynomial (Fin (r + 1) × ℕ) ℚ) x, f ((eqIterated k i).2.1 (Ideal.Quotient.mk _ a) *
    x) = (eqIterated k i').2.1 (Ideal.Quotient.mk _ a) * f x) ∧
  ∀ (b : EqCohomology k) x, f ((eqIterated k i).2.2 b * x) = (eqIterated k i').2.2 b * f x

/-- The 2-morphisms `H^{G,i}_k{t} → H^{G,i'}_k{t'}` of `EqFlag_N`: degree-preserving bimodule
maps, an element of degree `d` in `H^{G,i}_k` having degree `d + t` in `H^{G,i}_k{t}`.
See more: Khovanov–Lauda III, Definition 6.10.
Catalogue: qt-def-the-additive-k-linear-2-category-eqflagn-the-equivariant-ana. -/
def eqTwoMorphisms (k : DimSeq r) (i i' : QuantumGroup.SignedSequence (Fin r)) (t t' : ℤ) :
    AddSubgroup ((eqIterated k i).1 →+ (eqIterated k i').1) where
  carrier := {f | IsEqBimodHom k f ∧
    ∀ e x, x ∈ eqIteratedDeg k i (e - t) → f x ∈ eqIteratedDeg k i' (e - t')}
  add_mem' {f g} hf hg := ⟨⟨fun a x => by simp only [AddMonoidHom.add_apply, hf.1.1, hg.1.1,
    mul_add], fun b x => by simp only [AddMonoidHom.add_apply, hf.1.2, hg.1.2, mul_add]⟩,
    fun e x hx => add_mem (hf.2 e x hx) (hg.2 e x hx)⟩
  zero_mem' := ⟨⟨fun a x => (mul_zero _).symm, fun b x => (mul_zero _).symm⟩,
    fun e x _ => zero_mem _⟩
  neg_mem' {f} hf := ⟨⟨fun a x => by simp only [AddMonoidHom.neg_apply, hf.1.1, mul_neg],
    fun b x => by simp only [AddMonoidHom.neg_apply, hf.1.2, mul_neg]⟩,
    fun e x hx => neg_mem (hf.2 e x hx)⟩

/-- The generating 1-morphisms `H^{G,j}_k{t} : H^G_k → H^G_{k'}` of `EqFlag_N` (objects: the
dimension sequences `Flag.Obj r N`, as for `Flag_N`): `j k = k'` and a shift `t`.
See more: Khovanov–Lauda III, Definition 6.10.
Catalogue: qt-def-the-additive-k-linear-2-category-eqflagn-the-equivariant-ana. -/
def EqFlag.Gen {N : ℕ} (k k' : Flag.Obj r N) : Type :=
  {p : QuantumGroup.SignedSequence (Fin r) × ℤ // signedAction p.1 k.1 = some k'.1}

/-- Generating 1-morphisms and degree-preserving bimodule maps form a category.
See more: Khovanov–Lauda III, Definition 6.10.
Catalogue: qt-def-the-additive-k-linear-2-category-eqflagn-the-equivariant-ana. -/
instance EqFlag.Gen.category {N : ℕ} (k k' : Flag.Obj r N) : Category (EqFlag.Gen k k') where
  Hom p q := eqTwoMorphisms k.1 p.1.1 q.1.1 p.1.2 q.1.2
  id _ := ⟨AddMonoidHom.id _, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ hx => hx⟩
  comp f g := ⟨g.1.comp f.1, ⟨fun a x => by simp only [AddMonoidHom.comp_apply, f.2.1.1, g.2.1.1],
    fun b x => by simp only [AddMonoidHom.comp_apply, f.2.1.2, g.2.1.2]⟩,
    fun e x hx => g.2.2 e _ (f.2.2 e x hx)⟩

/-- The 2-morphisms of `EqFlag_N` form abelian groups, bilinearly composed.
See more: Khovanov–Lauda III, Definition 6.10.
Catalogue: qt-def-the-additive-k-linear-2-category-eqflagn-the-equivariant-ana. -/
instance EqFlag.Gen.preadditive {N : ℕ} (k k' : Flag.Obj r N) : Preadditive (EqFlag.Gen k k') where
  homGroup _ _ := AddSubgroup.toAddCommGroup _
  add_comp _ _ _ _ _ g := Subtype.ext (AddMonoidHom.ext fun _ => map_add g.1 _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (AddMonoidHom.ext fun _ => rfl)

/-- The constants `ℚ → H^{G,i}_k` of the left ring of `H^{G,i}_k`.
See more: Khovanov–Lauda III, Definition 6.10.
Catalogue: qt-def-the-additive-k-linear-2-category-eqflagn-the-equivariant-ana. -/
def eqRatConst (k : DimSeq r) (i : QuantumGroup.SignedSequence (Fin r)) :
    ℚ →+* (eqIterated k i).1 :=
  ((eqIterated k i).2.1.comp (Ideal.Quotient.mk _)).comp C

/-- The 2-morphisms `H^{G,i}_k{t} → H^{G,i'}_k{t'}` form a `ℚ`-vector space, `c • f = c · f`.
See more: Khovanov–Lauda III, Definition 6.10.
Catalogue: qt-def-the-additive-k-linear-2-category-eqflagn-the-equivariant-ana. -/
instance eqTwoMorphisms.module (k : DimSeq r) (i i' : QuantumGroup.SignedSequence (Fin r))
    (t t' : ℤ) : Module ℚ (eqTwoMorphisms k i i' t t') where
  smul c f := ⟨(AddMonoidHom.mulLeft (eqRatConst k i' c)).comp f.1,
    ⟨fun a x => show eqRatConst k i' c * f.1 _ = _ * (eqRatConst k i' c * f.1 x) by
      rw [f.2.1.1, mul_left_comm], fun b x => show eqRatConst k i' c * f.1 _ = _ by
      rw [f.2.1.2, mul_left_comm]; rfl⟩,
    fun e x hx => by
      have hcoh : ∀ {m : ℕ} (K : DimSeq m) (φ : ℚ →+* EqCohomology K) {d : ℤ}
          {y : EqCohomology K}, y ∈ eqCohomDeg K d → φ c * y ∈ eqCohomDeg K d := by
        rintro m K φ d _ ⟨p, hp, rfl⟩
        refine ⟨c • p, Submodule.smul_mem _ c hp, ?_⟩
        change Ideal.Quotient.mk _ (c • p) = φ c * Ideal.Quotient.mk _ p
        rw [← C_mul', map_mul]
        exact congrArg (· * _)
          (RingHom.congr_fun (RingHom.ext_rat ((Ideal.Quotient.mk _).comp C) φ) c)
      have hit : ∀ (j : QuantumGroup.SignedSequence (Fin r)) {d : ℤ} {y : (eqIterated k j).1},
          y ∈ eqIteratedDeg k j d → eqRatConst k j c * y ∈ eqIteratedDeg k j d
        | [], _, _, hy => hcoh k (eqRatConst k []) hy
        | [s], _, _, hy => hcoh _ (eqRatConst k [s]) hy
        | s :: s' :: t, d, y, hy => by
          let _ := (eqTwoStep s (signedAction (s' :: t) k)).2.2.toAlgebra
          let _ := (eqIterated k (s' :: t)).2.1.toAlgebra
          refine (AddSubgroup.closure_le (K := (eqIteratedDeg k (s :: s' :: t) d).comap
            (AddMonoidHom.mulLeft (eqRatConst k (s :: s' :: t) c)))).2 ?_ hy
          rintro _ ⟨a, b, p, ha, hb, rfl⟩
          refine AddSubgroup.subset_closure ⟨_, b, p, hcoh _
            (((eqTwoStep s (signedAction (s' :: t) k)).2.1.comp (Ideal.Quotient.mk _)).comp C)
              ha, hb, ?_⟩
          exact ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
            (congrArg _ (one_mul b))).symm
      exact hit i' (f.2.2 e x hx)⟩
  one_smul f := Subtype.ext (AddMonoidHom.ext fun x =>
    show eqRatConst k i' 1 * f.1 x = f.1 x by rw [map_one, one_mul])
  mul_smul a b f := Subtype.ext (AddMonoidHom.ext fun x =>
    show eqRatConst k i' (a * b) * f.1 x = eqRatConst k i' a * (eqRatConst k i' b * f.1 x) by
      rw [map_mul, mul_assoc])
  smul_zero a := Subtype.ext (AddMonoidHom.ext fun x => mul_zero (eqRatConst k i' a))
  smul_add a f g := Subtype.ext (AddMonoidHom.ext fun x => mul_add (eqRatConst k i' a) _ _)
  add_smul a b f := Subtype.ext (AddMonoidHom.ext fun x =>
    show eqRatConst k i' (a + b) * f.1 x = eqRatConst k i' a * f.1 x + eqRatConst k i' b * f.1 x by
      rw [map_add, add_mul])
  zero_smul f := Subtype.ext (AddMonoidHom.ext fun x =>
    show eqRatConst k i' 0 * f.1 x = 0 by rw [map_zero, zero_mul])

/-- Composition of 2-morphisms of `EqFlag_N` is `ℚ`-bilinear.
See more: Khovanov–Lauda III, Definition 6.10.
Catalogue: qt-def-the-additive-k-linear-2-category-eqflagn-the-equivariant-ana. -/
instance EqFlag.Gen.linear {N : ℕ} (k k' : Flag.Obj r N) : Linear ℚ (EqFlag.Gen k k') where
  homModule p q := eqTwoMorphisms.module k.1 p.1.1 q.1.1 p.1.2 q.1.2
  smul_comp _ _ _ c f g := Subtype.ext (AddMonoidHom.ext fun x => g.2.1.1 (C c) (f.1 x))
  comp_smul _ _ _ _ _ _ := rfl

/-- The hom-category `EqFlag_N(k, k')`: the idempotent completion (Karoubi envelope) of the finite
direct sums of the `H^{G,j}_k{t}`.
See more: Khovanov–Lauda III, Definition 6.10.
Catalogue: qt-def-the-additive-k-linear-2-category-eqflagn-the-equivariant-ana. -/
abbrev EqFlag.Hom {N : ℕ} (k k' : Flag.Obj r N) := Idempotents.Karoubi (Mat_ (EqFlag.Gen k k'))

/-- The 2-morphisms `EqFlag*_N(H^{G,i}_k{t}, H^{G,i'}_k{t'}) = ⊕_s EqFlag_N(H^{G,i}_k{t + s},
H^{G,i'}_k{t'})`: the sums of homogeneous bimodule maps of all degrees (a map of degree `s` being
degree-preserving from the source shifted by `s`).
See more: Khovanov–Lauda III, §6.3.2, unnumbered (eq. 6.29).
Catalogue: qt-def-the-graded-additive-subcategory-eqflag-n-of-bim. -/
def eqGradedTwoMorphisms (k : DimSeq r) (i i' : QuantumGroup.SignedSequence (Fin r)) (t t' : ℤ) :
    AddSubgroup ((eqIterated k i).1 →+ (eqIterated k i').1) :=
  ⨆ s : ℤ, eqTwoMorphisms k i i' (t + s) t'

/-- The equivariant dual generators (6.30): `x̄(k)_{j,0} = 1`,
`x̄(k)_{j,α} = -∑_{f=1}^{α} x(k)_{j,f} x̄(k)_{j,α-f}` (the coefficients of `x_j(t)⁻¹`).
See more: Khovanov–Lauda III, §6.3.3, unnumbered (equation 6.30).
Catalogue: qt-def-redefined-equivariant-dual-generators-x-k-j. -/
def eqDualGen (k : DimSeq r) (j : Fin (r + 1)) : ℕ → EqCohomology k
  | 0 => 1
  | α + 1 => -∑ f : Fin (α + 1), eqGen k j (f + 1) * eqDualGen k j (α - f)

/-- The specialisation `H^G_k → H_k` (the Whitney relation imposed), along which the
equivariant and ordinary dual generators are compared.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (equation 6.30).
Catalogue: qt-def-redefined-equivariant-dual-generators-x-k-j. -/
def eqSpecialize (k : DimSeq r) : EqCohomology k →+* Cohomology k :=
  Ideal.Quotient.factor (by
    unfold eqRelations relations
    split_ifs
    · exact Ideal.span_le.2 fun _ ⟨j, a, h, hp⟩ =>
        Ideal.mem_sup_right (Ideal.subset_span ⟨j, a, by omega, hp⟩)
    · exact le_rfl)

/-- Bubble diagrams evaluated in `H^G_k`, dual bubbles by the redefined dual generators.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
def eqBubbleEval (k : DimSeq r) : MvPolynomial (BubbleLabel r) ℚ →ₐ[ℚ] EqCohomology k :=
  aeval fun b => if b.2.2 then eqDualGen k b.1 b.2.1 else eqGen k b.1 b.2.1

/-- The dot `ξ` on the line of the letter `s`, in `H^{G,s}_o`.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
def eqLetterXi (s : ℤˣ × Fin r) (o : Option (DimSeq r)) : (eqTwoStep s o).1 :=
  (Ideal.Quotient.mk _ (X (s.2.succ.castSucc, 0)) : EqCohomology
    (plusSeq ((if s.1 = 1 then o else signedStep s o).getD emptySeq) s.2))

/-- The line of `s` carrying `d.1` dots, with the bubble diagram `d.2` to its right.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
def eqLetterDiagram (s : ℤˣ × Fin r) (o : Option (DimSeq r))
    (d : ℕ × MvPolynomial (BubbleLabel r) ℚ) : (eqTwoStep s o).1 :=
  eqLetterXi s o ^ d.1 * (eqTwoStep s o).2.2 (eqBubbleEval _ d.2)

/-- Parallel lines coloured by `i` in `H^{G,i}_k`, line `α` with `(d α).1` dots and region `α` to
its right with the bubbles `(d α).2`.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
def eqStrandDiagram (k : DimSeq r) : (i : QuantumGroup.SignedSequence (Fin r)) →
    List (ℕ × MvPolynomial (BubbleLabel r) ℚ) → (eqIterated k i).1
  | [], d => eqBubbleEval k (d.headD (0, 1)).2
  | [s], d => eqLetterDiagram s (some k) (d.headD (0, 1))
  | s :: s' :: t, d =>
    letI := (eqTwoStep s (signedAction (s' :: t) k)).2.2.toAlgebra
    letI := (eqIterated k (s' :: t)).2.1.toAlgebra
    (eqLetterDiagram s (signedAction (s' :: t) k) (d.headD (0, 1)) ⊗ₜ
        eqStrandDiagram k (s' :: t) d.tail :
      (eqTwoStep s (signedAction (s' :: t) k)).1 ⊗[EqRingOf (signedAction (s' :: t) k)]
        (eqIterated k (s' :: t)).1)

/-- `ΓG_N(E_i 1_λ{t})` for a signed sequence `i`, in `EqFlag_N(k, k')`: `H^{G,i}_k{t + shift}` if
`i k = k'`, the last letter acting first; the zero object otherwise (on objects `ΓG_N` is
`gammaObj`).
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
def eqGammaOne {N : ℕ} (k k' : Flag.Obj r N) (i : QuantumGroup.SignedSequence (Fin r)) (t : ℤ) :
    Mat_ (EqFlag.Gen k k') :=
  if h : signedAction i k.1 = some k'.1 then
    { ι := Unit, X := fun _ => ⟨(i, t + wordShift k.1 i), h⟩ }
  else { ι := Empty, X := Empty.elim }

/-- `ΓG(cup)(1) = ∑_{f=0}^{m} (-1)^{m-f} ξ_i^f ⊗ x(k)_{b,m-f}` in `H^{G,cupWord}_k`.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
def eqCupElement (k : DimSeq r) (i : Fin r) (cw : Bool) : (eqIterated k (cupWord i cw)).1 :=
  ∑ f ∈ Finset.range (blockSize k (cupBlock i cw) + 1),
    (-1 : ℤ) ^ (blockSize k (cupBlock i cw) - f) •
    eqStrandDiagram k (cupWord i cw) [(f, 1), (0, X (cupBlock i cw,
      blockSize k (cupBlock i cw) - f, false))]

/-- The image of the cup, `H^G_k → H^{G,cupWord}_k`, `b ↦ b · ΓG(cup)(1)`.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
def eqCup (k : DimSeq r) (i : Fin r) (cw : Bool) :
    EqCohomology k →+ (eqIterated k (cupWord i cw)).1 :=
  (AddMonoidHom.mulRight (eqCupElement k i cw)).comp
    (eqIterated k (cupWord i cw)).2.2.toAddMonoidHom

/-- `ΓG(cap)(ξ^{α₁} ⊗ ξ^{α₂})`, `a = α₁ + α₂`: `(-1)^e x̄(k)_{b,e}` with the redefined dual
generator, `e = capExponent`; `0` for `e < 0`.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
def eqCapValue (k : DimSeq r) (i : Fin r) (cw : Bool) (a : ℕ) : EqCohomology k :=
  if capExponent k i cw a < 0 then 0 else (-1 : ℤ) ^ (capExponent k i cw a).toNat •
    eqDualGen k (cupBlock i !cw) (capExponent k i cw a).toNat

/-- The image of the cap: a bimodule map `H^{G,cupWord}_k → H^G_k` with the values `eqCapValue` on
the `ξ`-monomials.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
structure EqCapImage (k : DimSeq r) (i : Fin r) (cw : Bool) where
  /-- The bimodule map. -/
  toHom : (eqIterated k (cupWord i cw)).1 →+ (eqIterated k []).1
  /-- `toHom` commutes with the left and right ring actions. -/
  isBimod : IsEqBimodHom k toHom
  /-- The values on the `ξ`-monomials `ξ^a ⊗ ξ^b`. -/
  apply_xi (a b : ℕ) :
    toHom (eqStrandDiagram k (cupWord i cw) [(a, 1), (b, 1)]) = eqCapValue k i cw (a + b)

/-- The image of the dot on the line of `s`: multiplication by `ξ_i` on `H^{G,s}_k`.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
def eqDotImage (k : DimSeq r) (s : ℤˣ × Fin r) :
    (eqTwoStep s (some k)).1 →+ (eqTwoStep s (some k)).1 :=
  AddMonoidHom.mulLeft (eqLetterXi s (some k))

/-- `ΓG(crossing)(ξ_i^a ⊗ ξ_j^b) ∈ H^{G,(+j)(+i)}_k`, by the formulas (6.8) of `Γ_N`, for the same
orientation `1 → 2 → ⋯ → n - 1` as `crossingValue`.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
def eqCrossingValue (k : DimSeq r) (i j : Fin r) (a b : ℕ) : (eqIterated k [(1, j), (1, i)]).1 :=
  let sd := fun p q : ℕ => eqStrandDiagram k [(1, j), (1, i)] [(p, 1), (q, 1)]
  if i = j then
    ∑ f ∈ Finset.range a, sd (a + b - 1 - f) f - ∑ g ∈ Finset.range b, sd (a + b - 1 - g) g
  else if (j : ℕ) + 1 = i then sd b (a + 1) - sd (b + 1) a
  else sd b a

/-- The image of the upward crossing: a bimodule map `H^{G,(+i)(+j)}_k → H^{G,(+j)(+i)}_k` with
the values `eqCrossingValue` on the `ξ`-monomials where its source is defined. There is exactly one.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
structure EqCrossingImage (k : DimSeq r) (i j : Fin r) where
  /-- The bimodule map. -/
  toHom : (eqIterated k [(1, i), (1, j)]).1 →+ (eqIterated k [(1, j), (1, i)]).1
  /-- `toHom` commutes with the left and right ring actions. -/
  isBimod : IsEqBimodHom k toHom
  /-- The values on the `ξ`-monomials `ξ_i^a ⊗ ξ_j^b`, where the source is defined. -/
  apply_xi (a b : ℕ) : (signedAction [(1, i), (1, j)] k).isSome →
    toHom (eqStrandDiagram k [(1, i), (1, j)] [(a, 1), (b, 1)]) = eqCrossingValue k i j a b

/-- `ΓG(crossing)(ξ_i^a ⊗ ξ_j^b) ∈ H^{G,(-j)(-i)}_k` for the downward crossing, by (6.9), for the
same orientation.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
def eqCrossingValueDown (k : DimSeq r) (i j : Fin r) (a b : ℕ) :
    (eqIterated k [(-1, j), (-1, i)]).1 :=
  let sd := fun p q : ℕ => eqStrandDiagram k [(-1, j), (-1, i)] [(p, 1), (q, 1)]
  if i = j then
    ∑ f ∈ Finset.range b, sd (a + b - 1 - f) f - ∑ g ∈ Finset.range a, sd (a + b - 1 - g) g
  else if (i : ℕ) + 1 = j then sd (b + 1) a - sd b (a + 1)
  else sd b a

/-- The image of the downward crossing: a bimodule map `H^{G,(-i)(-j)}_k → H^{G,(-j)(-i)}_k` with
the values `eqCrossingValueDown` on the `ξ`-monomials where its source is defined. There is exactly
one.
See more: Khovanov–Lauda III, §6.3.3, unnumbered (opening paragraphs).
Catalogue: qt-con-the-equivariant-2-representation-g-n-u-eqflag-n. -/
structure EqCrossingImageDown (k : DimSeq r) (i j : Fin r) where
  /-- The bimodule map. -/
  toHom : (eqIterated k [(-1, i), (-1, j)]).1 →+ (eqIterated k [(-1, j), (-1, i)]).1
  /-- `toHom` commutes with the left and right ring actions. -/
  isBimod : IsEqBimodHom k toHom
  /-- The values on the `ξ`-monomials `ξ_i^a ⊗ ξ_j^b`, where the source is defined. -/
  apply_xi (a b : ℕ) : (signedAction [(-1, i), (-1, j)] k).isSome →
    toHom (eqStrandDiagram k [(-1, i), (-1, j)] [(a, 1), (b, 1)]) = eqCrossingValueDown k i j a b

end NStepFlag
