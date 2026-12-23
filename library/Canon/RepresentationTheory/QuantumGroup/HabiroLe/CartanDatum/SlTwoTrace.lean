import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.SlTwoRMatrix

noncomputable section

open TensorProduct

namespace QuantumGroup.SlTwoTrace

open DrinfeldJimbo

section Coordinates

variable {K : Type*} [Field K]

/-- In the standard basis of `K^M`, the entry `(i, j)` of `Tr₂(Z)` is `Σ_b Z^{(i, b)}_{(j, b)}`,
the sum over the repeated last index.
See more: Murakami, An introduction to the volume conjecture, Definition 2.3, pdf p. 4.
Catalogue: qt-con-quantum-group-invariant. -/
theorem partialTrace_single_apply {M : ℕ} (Z : Module.End K ((Fin M → K) ⊗[K] (Fin M → K)))
    (i j : Fin M) :
    LinearMap.partialTrace K (Fin M → K) (Fin M → K) Z (Pi.single j 1) i =
      ∑ b, ((Pi.basisFun K (Fin M)).tensorProduct (Pi.basisFun K (Fin M))).repr
        (Z (Pi.single j 1 ⊗ₜ Pi.single b 1)) (i, b) := by
  obtain ⟨x, rfl⟩ := (homTensorHomEquiv K (Fin M → K) (Fin M → K) (Fin M → K)
    (Fin M → K)).surjective Z
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul g h =>
    rw [homTensorHomEquiv_apply, homTensorHomMap_apply, SlTwoBraiding.partialTrace_map]
    simp only [TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
      Pi.basisFun_repr, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin M)), Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy, Finsupp.add_apply,
      Finset.sum_add_distrib]

end Coordinates

section Schur

variable {k : Type*} [Field k]

open SlTwoModule

/-- `w^{2m} ≠ 1` for `m ≠ 0`, `w = v_i`: the parameter is not a root of unity.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem eq_zero_of_param_zpow_two_mul (D : CartanDatum Unit) {m : ℤ}
    (h : (param (k := k) D) ^ (2 * m) = 1) : m = 0 := by
  have key : ∀ n : ℕ, (param (k := k) D) ^ (2 * ((n + 1 : ℕ) : ℤ)) ≠ 1 := by
    intro n hn
    have hv := congrArg (fun u : (RatFunc k)ˣ => (u : RatFunc k)) hn
    simp only [Units.val_one] at hv
    rw [show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, Units.val_pow_eq_pow_val, mul_comm, pow_mul, sq] at hv
    have hinv := inv_eq_of_mul_eq_one_right hv
    exact SlTwoRMatrix.param_pow_sub_inv_ne_zero D n (by rw [hinv, sub_self])
  by_contra hm
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by exact_mod_cast hm)
    exact key n' h
  · have hn : n ≠ 0 := by omega
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [mul_neg, zpow_neg, inv_eq_one] at h
    exact key n' h

/-- `K_μ` acts on the coordinates of `V_N` by `v_l ↦ w^{μ λ_l} v_l`, `λ_l = N - 1 - 2l`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_K_apply (D : CartanDatum Unit) (N : ℕ) (μ : Unit → ℤ) (v : Fin N → RatFunc k)
    (l : Fin N) :
    rep k D N (K μ) v l = ((param D ^ (μ () * weight N l) : (RatFunc k)ˣ) : RatFunc k) * v l := by
  simp [rep, matRep_K, kMat, Matrix.mulVec_diagonal]

/-- `K_μ e_j = w^{μ λ_j} e_j` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_K_single (D : CartanDatum Unit) (N : ℕ) (μ : Unit → ℤ) (j : Fin N) :
    rep k D N (K μ) (Pi.single j 1) =
      ((param D ^ (μ () * weight N j) : (RatFunc k)ˣ) : RatFunc k) • Pi.single j 1 := by
  ext l
  rw [rep_K_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hl : l = j
  · subst hl; rfl
  · simp [hl]

/-- The entry `l` of `F e_j` on `V_N` is `1` if `l = j + 1` and `0` otherwise.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_F_single_apply (D : CartanDatum Unit) (N : ℕ) (j l : Fin N) :
    rep k D N (F ()) (Pi.single j 1) l = if (l : ℕ) = j + 1 then 1 else 0 := by
  rw [SlTwoRMatrix.rep_single_apply, matRep_F]
  rfl

/-- `F e_j = e_{j+1}` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_F_single_succ (D : CartanDatum Unit) (N : ℕ) (j j' : Fin N) (h : (j' : ℕ) = j + 1) :
    rep k D N (F ()) (Pi.single j 1) = Pi.single j' 1 := by
  ext l
  rw [rep_F_single_apply, Pi.single_apply]
  by_cases hl : l = j'
  · subst hl; simp [h]
  · rw [if_neg hl, if_neg]
    intro h'
    exact hl (Fin.ext (h'.trans h.symm))

/-- Schur's lemma for `V_N`: an operator that commutes with `ρ_N(K_α)` and `ρ_N(F)` is the scalar
`T_{ii}` (any `i`): `K_α` has the distinct eigenvalues `w^{N-1-2j}` on the basis (`w` is not a
root of unity), so `T` is diagonal, and `F e_j = e_{j+1}` makes the diagonal constant.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem eq_smul_one_of_commute (D : CartanDatum Unit) (N : ℕ)
    (T : Module.End (RatFunc k) (Fin N → RatFunc k))
    (hK : Commute T (rep k D N (K fun _ => 1))) (hF : Commute T (rep k D N (F ())))
    (i : Fin N) : T = T (Pi.single i 1) i • 1 := by
  have hdiag : ∀ j l : Fin N, l ≠ j → T (Pi.single j 1) l = 0 := by
    intro j l hlj
    have h := congrArg (fun S : Module.End (RatFunc k) (Fin N → RatFunc k) =>
      S (Pi.single j 1) l) hK.eq
    simp only [Module.End.mul_apply, rep_K_single, map_smul, Pi.smul_apply, smul_eq_mul,
      rep_K_apply] at h
    by_contra hne
    have hc := mul_right_cancel₀ hne h
    have hu : (param (k := k) D) ^ (1 * weight N j) = (param (k := k) D) ^ (1 * weight N l) :=
      Units.ext hc
    have h2 : (param (k := k) D) ^ (2 * ((l : ℤ) - j)) = 1 := by
      rw [show (2 : ℤ) * ((l : ℤ) - j) = 1 * weight N j - 1 * weight N l by
        simp only [weight]; ring, zpow_sub, hu, mul_inv_cancel]
    have h3 := eq_zero_of_param_zpow_two_mul D h2
    exact hlj (Fin.ext (by omega))
  have hvec : ∀ j : Fin N, T (Pi.single j 1) = T (Pi.single j 1) j • Pi.single j 1 := by
    intro j
    ext l
    by_cases hl : l = j
    · subst hl; simp
    · simp [hdiag j l hl, hl]
  have hstep : ∀ j j' : Fin N, (j' : ℕ) = j + 1 →
      T (Pi.single j' 1) j' = T (Pi.single j 1) j := by
    intro j j' hj
    have h := congrArg (fun S : Module.End (RatFunc k) (Fin N → RatFunc k) =>
      S (Pi.single j 1) j') hF.eq
    simp only [Module.End.mul_apply] at h
    rw [rep_F_single_succ D N j j' hj, hvec j, map_smul, rep_F_single_succ D N j j' hj] at h
    simpa using h
  have h0 : ∀ (n : ℕ) (hn : n < N), T (Pi.single ⟨n, hn⟩ 1) ⟨n, hn⟩ =
      T (Pi.single ⟨0, by omega⟩ 1) ⟨0, by omega⟩ := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      rw [hstep ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl, ih]
  have hall : ∀ j : Fin N, T (Pi.single j 1) j = T (Pi.single i 1) i := by
    intro j
    have hj := h0 j j.2
    have hi := h0 i i.2
    simp only [Fin.eta] at hj hi
    rw [hj, hi]
  refine (Pi.basisFun (RatFunc k) (Fin N)).ext fun j => ?_
  rw [Pi.basisFun_apply, hvec j, hall j]
  simp

/-- Schur's lemma for `V_N`: the commutant of `ρ_N(U_q(sl₂))` in `End(V_N)` is the scalars.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem exists_eq_smul_one_of_commute_rep (D : CartanDatum Unit) (N : ℕ)
    (T : Module.End (RatFunc k) (Fin N → RatFunc k))
    (hT : ∀ x : UqRoot k (Matrix.of D.pairing), Commute T (rep k D N x)) : ∃ c : RatFunc k, T = c • 1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    exact ⟨0, LinearMap.ext fun v => Subsingleton.elim _ _⟩
  · exact ⟨_, eq_smul_one_of_commute D N T (hT _) (hT _) ⟨0, hN⟩⟩

/-- The quantum integer `[n]` at `w = v_i` is nonzero for `n ≠ 0`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem balancedInt_param_ne_zero (D : CartanDatum Unit) {n : ℤ} (hn : n ≠ 0) :
    balancedInt (param (k := k) D) n ≠ 0 := by
  intro h
  have hs := sub_inv_mul_balancedInt (param (k := k) D) n
  rw [h, mul_zero, eq_comm, sub_eq_zero] at hs
  have hu : (param (k := k) D) ^ n = (param (k := k) D) ^ (-n) := Units.ext hs
  have h2 : (param (k := k) D) ^ (2 * n) = 1 := by
    rw [two_mul, zpow_add]
    nth_rewrite 1 [hu]
    rw [← zpow_add, neg_add_cancel, zpow_zero]
  exact hn (eq_zero_of_param_zpow_two_mul D h2)

/-- `E e_{j+1} = [j+1][N-j-1] e_j` on `V_N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_E_single_succ (D : CartanDatum Unit) (N : ℕ) (j j' : Fin N) (h : (j' : ℕ) = j + 1) :
    rep k D N (E ()) (Pi.single j' 1) =
      (balancedInt (param (k := k) D) (j' : ℤ) * balancedInt (param (k := k) D) ((N : ℤ) - j')) •
        (Pi.single j 1 : Fin N → RatFunc k) := by
  ext l
  rw [SlTwoRMatrix.rep_single_apply, matRep_E, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hl : l = j
  · subst hl
    simp [eMat, h]
  · rw [if_neg hl, mul_zero]
    simp only [eMat, Matrix.of_apply]
    rw [if_neg]
    intro h'
    exact hl (Fin.ext (by omega))

/-- The coordinate `l + 1` of `F u` is the coordinate `l` of `u`, on `V_N`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_F_apply_succ (D : CartanDatum Unit) (N : ℕ) (u : Fin N → RatFunc k) (l l' : Fin N)
    (h : (l' : ℕ) = l + 1) : rep k D N (F ()) u l' = u l := by
  simp only [rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, matRep_F,
    Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, fMat, Matrix.of_apply]
  rw [Finset.sum_eq_single l]
  · simp [h]
  · intro j _ hj
    rw [if_neg, zero_mul]
    intro h'
    exact hj (Fin.ext (by omega))
  · simp

/-- `V_N` is irreducible: a subspace stable under `ρ_N(U_q(sl₂))` is `0` or `V_N`. A nonzero
vector of it is pushed by a power of `F` to a nonzero multiple of the lowest vector `e_{N-1}`
(the kernel of `F`), and the powers of `E` reach every `e_j`, the quantum integers `[j][N-j]`
being nonzero for `0 < j < N`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_irreducible (D : CartanDatum Unit) (N : ℕ)
    (W : Submodule (RatFunc k) (Fin N → RatFunc k))
    (hW : ∀ x : UqRoot k (Matrix.of D.pairing), ∀ v ∈ W, rep k D N x v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := by
    rcases N with _ | M
    · exact absurd (Subsingleton.elim v 0) hv0
    · exact ⟨M, rfl⟩
  have hpowW : ∀ (n : ℕ) (u : Fin (M + 1) → RatFunc k), u ∈ W →
      (rep k D (M + 1) (F ()) ^ n) u ∈ W := by
    intro n
    induction n with
    | zero => intro u hu; simpa using hu
    | succ n ih =>
      intro u hu
      rw [pow_succ', Module.End.mul_apply]
      exact hW _ _ (ih u hu)
  have hex : ∃ m : ℕ, (rep k D (M + 1) (F ()) ^ (m + 1)) v = 0 :=
    ⟨M, by rw [SlTwoRMatrix.rep_F_pow, LinearMap.zero_apply]⟩
  classical
  let m := Nat.find hex
  have hm : (rep k D (M + 1) (F ()) ^ (m + 1)) v = 0 := Nat.find_spec hex
  have hu0 : (rep k D (M + 1) (F ()) ^ m) v ≠ 0 := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, pow_zero, Module.End.one_apply]; exact hv0
    · have := Nat.find_min hex (show m - 1 < m by omega)
      rwa [show m - 1 + 1 = m by omega] at this
  set u := (rep k D (M + 1) (F ()) ^ m) v with hu
  have huW : u ∈ W := hpowW m v hvW
  have hFu : rep k D (M + 1) (F ()) u = 0 := by
    rw [hu, ← Module.End.mul_apply, ← pow_succ']; exact hm
  have hcoord : ∀ l : Fin (M + 1), l ≠ Fin.last M → u l = 0 := by
    intro l hl
    have hl' : (l : ℕ) + 1 < M + 1 := by
      have := Fin.val_lt_last hl
      omega
    rw [← rep_F_apply_succ D (M + 1) u l ⟨l + 1, hl'⟩ rfl, hFu, Pi.zero_apply]
  have hlast : u (Fin.last M) ≠ 0 := by
    intro h
    apply hu0
    ext l
    by_cases hl : l = Fin.last M
    · rw [hl, h, Pi.zero_apply]
    · rw [hcoord l hl, Pi.zero_apply]
  have heLast : Pi.single (Fin.last M) (1 : RatFunc k) ∈ W := by
    have key : (u (Fin.last M))⁻¹ • u = Pi.single (Fin.last M) 1 := by
      ext l
      by_cases hl : l = Fin.last M
      · subst hl; simp [inv_mul_cancel₀ hlast]
      · simp [hcoord l hl, hl]
    have hs := W.smul_mem (u (Fin.last M))⁻¹ huW
    rwa [key] at hs
  have hdown : ∀ (n : ℕ) (hn : n < M + 1), Pi.single (⟨M - n, by omega⟩ : Fin (M + 1))
      (1 : RatFunc k) ∈ W := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 : (⟨M - 0, by omega⟩ : Fin (M + 1)) = Fin.last M := Fin.ext (by simp)
      rw [h0]
      exact heLast
    | succ n ih =>
      intro hn
      have hprev := hW (E ()) _ (ih (by omega))
      rw [rep_E_single_succ D (M + 1) ⟨M - (n + 1), by omega⟩ ⟨M - n, by omega⟩
        (by simp only; omega)] at hprev
      have hc : balancedInt (param (k := k) D) ((M - n : ℕ) : ℤ) *
          balancedInt (param (k := k) D) (((M + 1 : ℕ) : ℤ) - ((M - n : ℕ) : ℤ)) ≠ 0 := by
        refine mul_ne_zero (balancedInt_param_ne_zero D ?_) (balancedInt_param_ne_zero D ?_)
        · omega
        · omega
      have hs := W.smul_mem (balancedInt (param (k := k) D) ((M - n : ℕ) : ℤ) *
          balancedInt (param (k := k) D) (((M + 1 : ℕ) : ℤ) - ((M - n : ℕ) : ℤ)))⁻¹ hprev
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hs
  have hall : ∀ j : Fin (M + 1), Pi.single j (1 : RatFunc k) ∈ W := by
    intro j
    have := hdown (M - j) (by omega)
    have hj : (⟨M - (M - j), by omega⟩ : Fin (M + 1)) = j := Fin.ext (by simp only; omega)
    rwa [hj] at this
  rw [Submodule.eq_top_iff']
  intro x
  rw [← (Pi.basisFun (RatFunc k) (Fin (M + 1))).sum_repr x]
  exact W.sum_mem fun j _ => W.smul_mem _ (by rw [Pi.basisFun_apply]; exact hall j)

end Schur

section Clauses

variable {k : Type*} [Field k]

open SlTwoModule

variable (k) in
/-- The enhancement `μ = ρ_N(K_{-α})` of `V_N` as an automorphism (inverse `ρ_N(K_α)`); for `sl₂`,
`2ρ = α`, so `μ` is the action of `K_{-2ρ}`, the group-like element `SlTwoBraiding.groupLike`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def muEquiv (D : CartanDatum Unit) (N : ℕ) :
    (Fin N → RatFunc k) ≃ₗ[RatFunc k] (Fin N → RatFunc k) :=
  LinearEquiv.ofLinearMap (rep k D N (SlTwoBraiding.groupLike k D))
    (rep k D N ↑(SlTwoBraiding.groupLike k D)⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.mul_inv, map_one, Module.End.one_eq_id])
    (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.inv_mul, map_one, Module.End.one_eq_id])

/-- `μ e_j = w^{-λ_j} e_j`, `λ_j = N - 1 - 2j`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem muEquiv_single (D : CartanDatum Unit) (N : ℕ) (j : Fin N) :
    muEquiv k D N (Pi.single j 1) =
      ((param D ^ (-1 * weight N j) : (RatFunc k)ˣ) : RatFunc k) • Pi.single j 1 :=
  rep_K_single D N _ j

end Clauses

end QuantumGroup.SlTwoTrace
