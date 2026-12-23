import Canon.Lemmas.SmallIndexSubfactors.BoxCentres.Invariance
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.UnitProjection
import Canon.Subfactor.Witnesses.StandardInvariantExistence
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeCompositionSeparation

/-!
# The tensor product differs from both free compositions

In the tensor product of two inclusions of indices `r`, `s` both projections `e ⊠ 1` and `1 ⊠ e'`
lie in the second relative commutant and absorb the Jones projection, with traces `r⁻¹` and `s⁻¹`.
The second level of a free composition has only one of these two traces. With `1` and the Jones
projection they span four dimensions, and for `r = 2` the products `(1 - e) ⊠ e'` have the weight
of the Jones projections on every level.

## Main results

* `FarTopology.Subfactor.four_le_finrank_of_idempotents`
* `FarTopology.Subfactor.exists_tensorModel`
* `FarTopology.Subfactor.exists_tensorModel_three_add_sqrt_five`
-/

open scoped InnerProductSpace ENNReal
open VonNeumannAlgebra (jonesIndex)
open SmallIndexSubfactors

namespace FarTopology.Subfactor

open _root_.Subfactor

universe u v w

/-- Two idempotents with product a third one, which both absorb, span four dimensions with it and
the identity when the functional `1 - f - g + f g` does not vanish. -/
theorem four_le_finrank_of_idempotents {A : Type*} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    (τ : A →ₗ[ℂ] ℂ) {f g e : A} (hff : f * f = f) (hgg : g * g = g) (hfg : f * g = e)
    (hgf : g * f = e) (hfe : f * e = e) (hge : g * e = e) (he : e ≠ 0)
    (hf : f ≠ e) (hg : g ≠ e) (hτ : τ 1 - τ f - τ g + τ e ≠ 0) : 4 ≤ Module.finrank ℂ A := by
  have hee : e * e = e := calc
    e * e = f * g * e := by rw [hfg]
    _ = e := by rw [mul_assoc, hge, hfe]
  have key : ∀ f : A, f * e = e → f ≠ e → ∀ x y : ℂ, x • f + y • e = 0 → x = 0 ∧ y = 0 := by
    intro f hfe hf x y h
    have h' := congrArg (· * e) h
    simp only [add_mul, smul_mul_assoc, hfe, hee, zero_mul, ← add_smul] at h'
    have hxy : y = -x := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 h').resolve_right he)
    subst hxy
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_eq_zero, sub_eq_zero] at h
    obtain rfl := h.resolve_right hf
    exact ⟨rfl, neg_zero⟩
  have hli : LinearIndependent ℂ ![1, f, g, e] := by
    refine Fintype.linearIndependent_iff.2 fun c h => ?_
    simp only [Fin.sum_univ_four, Matrix.cons_val] at h
    have h1 := congrArg (f * ·) h
    have h2 := congrArg (g * ·) h
    simp only [mul_add, mul_smul_comm, mul_one, hff, hgg, hfg, hgf, hfe, hge, mul_zero] at h1 h2
    obtain ⟨a1, a2⟩ := key f hfe hf (c 0 + c 1) (c 2 + c 3) (by rw [← h1]; module)
    obtain ⟨b1, b2⟩ := key g hge hg (c 0 + c 2) (c 1 + c 3) (by rw [← h2]; module)
    have hc : c 1 = -c 0 ∧ c 2 = -c 0 ∧ c 3 = c 0 :=
      ⟨by linear_combination a1, by linear_combination b1, by linear_combination a2 - b1⟩
    have h0 := congrArg τ h
    simp only [map_add, map_smul, map_zero, hc.1, hc.2.1, hc.2.2, smul_eq_mul] at h0
    obtain hc0 : c 0 = 0 := (mul_eq_zero.1 (show c 0 * (τ 1 - τ f - τ g + τ e) = 0 by
      linear_combination h0)).resolve_right hτ
    intro i
    fin_cases i <;> simp [hc0, hc.1, hc.2.1, hc.2.2]
  simpa using hli.fintype_card_le_finrank

/-- A pure operator of a tensor level that commutes with the one two below lies in the relative
commutant. -/
theorem rep_pure_mem_relativeCommutant {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F]
    (A : VectorTower E) (B : VectorTower F) {i : ℕ} {p : E →L[ℂ] E} {q : F →L[ℂ] F}
    (hp : p ∈ A.level (i + 2)) (hq : q ∈ B.level (i + 2))
    (hp0 : ∀ a ∈ A.level i, p * a = a * p) (hq0 : ∀ b ∈ B.level i, q * b = b * q) :
    (A.tensorData B).rep (A.pure B (A.mem_union hp) (B.mem_union hq)) ∈
      relativeCommutant ((A.tensorData B).level (A.tensorLevel B) i)
        ((A.tensorData B).level (A.tensorLevel B) (i + 2)) := by
  refine Tower.mem_relativeCommutant_iff.2 ⟨TracialData.rep_mem_subAlg
    ((A.mem_tensorLevel B).2 (opTensor_mem hp hq)), fun x hx =>
      (TracialData.rep_mul_comm_of_mem_subAlg (fun c hc => Subtype.ext ?_) hx).symm⟩
  show opTensor p q * _ = _ * opTensor p q
  refine tensorAlg_induction (P := fun z => opTensor p q * z = z * opTensor p q)
    (fun a ha b hb => ?_) (fun u v hu hv => by rw [mul_add, add_mul, hu, hv])
    ((A.mem_tensorLevel B).1 hc)
  rw [opTensor_mul, opTensor_mul, hp0 a ha, hq0 b hb]

variable {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (A : VectorTower E) (B : VectorTower F)

/-- The trace of a pure operator. -/
theorem vecTr_rep_pure {a : E →L[ℂ] E} {b : F →L[ℂ] F} (ha : a ∈ A.union) (hb : b ∈ B.union) :
    (A.tensorData B).vecTr ((A.tensorData B).rep (A.pure B ha hb)) = A.tr a * B.tr b := by
  rw [TracialData.vecTr_apply, TracialData.inner_Ω_rep, A.tensorData_tr B]
  exact A.inner_opTensor B a b

/-- Pure operators multiply factor by factor. -/
theorem rep_pure_mul {a c : E →L[ℂ] E} {b d : F →L[ℂ] F} (ha : a ∈ A.union) (hb : b ∈ B.union)
    (hc : c ∈ A.union) (hd : d ∈ B.union) :
    (A.tensorData B).rep (A.pure B ha hb) * (A.tensorData B).rep (A.pure B hc hd) =
      (A.tensorData B).rep (A.pure B (mul_mem ha hc) (mul_mem hb hd)) := by
  rw [← TracialData.rep_mul]
  exact congrArg (A.tensorData B).rep (Subtype.ext (opTensor_mul a c b d))

/-- **The box `A 0 2` of a tensor product has dimension at least four.** -/
theorem four_le_finrank_tensor {P Q : VonNeumannAlgebra (A.tensorData B).Space}
    (hT : IsJonesTower P Q ((A.tensorData B).level (A.tensorLevel B))
      ((A.tensorData B).jonesProj (A.tensorProj B)) (A.tensorData B).vecTr)
    (hA : A.tr (A.proj 1) ≠ 1) (hB : B.tr (B.proj 1) ≠ 1) :
    4 ≤ Module.finrank ℂ (relativeCommutant ((A.tensorData B).level (A.tensorLevel B) 0)
      ((A.tensorData B).level (A.tensorLevel B) 2)) := by
  set D := A.tensorData B
  have hf := rep_pure_mem_relativeCommutant A B (A.algebraic.e_mem 0) (one_mem _)
    (fun a ha => A.algebraic.e_commute 0 ha) (fun b _ => by rw [one_mul, mul_one])
  have hg := rep_pure_mem_relativeCommutant A B (one_mem _) (B.algebraic.e_mem 0)
    (fun a _ => by rw [one_mul, mul_one]) (fun b hb => B.algebraic.e_commute 0 hb)
  have he := rep_pure_mem_relativeCommutant A B (A.algebraic.e_mem 0) (B.algebraic.e_mem 0)
    (fun a ha => A.algebraic.e_commute 0 ha) (fun b hb => B.algebraic.e_commute 0 hb)
  have : Module.Finite ℂ
      (relativeCommutant (D.level (A.tensorLevel B) 0) (D.level (A.tensorLevel B) 2)) :=
    hT.finite_relativeCommutant 2
  refine four_le_finrank_of_idempotents
    (D.vecTr.comp ((relativeCommutant (D.level (A.tensorLevel B) 0)
      (D.level (A.tensorLevel B) 2)).toSubalgebra.val.toLinearMap))
    (f := ⟨_, hf⟩) (g := ⟨_, hg⟩) (e := ⟨_, he⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 6
    refine Subtype.ext ?_
    simp only [MulMemClass.coe_mul]
    refine (rep_pure_mul A B _ _ _ _).trans (congrArg D.rep (Subtype.ext ?_))
    show opTensor _ _ = opTensor _ _
    simp only [one_mul, mul_one, A.algebraic.e_mul_self 0, B.algebraic.e_mul_self 0]
  · exact fun h => hT.isAlgebraic.e_ne_zero 0 (congrArg Subtype.val h :)
  all_goals
    have htA : A.tr (A.proj 1) ≠ 0 := by
      obtain ⟨t, ht, ht'⟩ := A.algebraic.exists_tau_pos
      rw [ht', Complex.ofReal_ne_zero]
      exact ht.ne'
    have htB : B.tr (B.proj 1) ≠ 0 := by
      obtain ⟨t, ht, ht'⟩ := B.algebraic.exists_tau_pos
      rw [ht', Complex.ofReal_ne_zero]
      exact ht.ne'
  · intro h
    have h' := congrArg D.vecTr (congrArg Subtype.val h :)
    have h1 : A.tr (A.proj 1) * B.tr 1 = A.tr (A.proj 1) * B.tr (B.proj 1) :=
      (vecTr_rep_pure A B (A.mem_union (A.algebraic.e_mem 0)) (one_mem _)).symm.trans
        (h'.trans (vecTr_rep_pure A B (A.mem_union (A.algebraic.e_mem 0))
          (B.mem_union (B.algebraic.e_mem 0))))
    rw [B.algebraic.tr_one] at h1
    exact hB (mul_left_cancel₀ htA h1).symm
  · intro h
    have h' := congrArg D.vecTr (congrArg Subtype.val h :)
    have h1 : A.tr 1 * B.tr (B.proj 1) = A.tr (A.proj 1) * B.tr (B.proj 1) :=
      (vecTr_rep_pure A B (one_mem _) (B.mem_union (B.algebraic.e_mem 0))).symm.trans
        (h'.trans (vecTr_rep_pure A B (A.mem_union (A.algebraic.e_mem 0))
          (B.mem_union (B.algebraic.e_mem 0))))
    rw [A.algebraic.tr_one] at h1
    exact hA (mul_right_cancel₀ htB h1).symm
  · have ha : A.proj 1 ∈ A.union := A.mem_union (A.algebraic.e_mem 0)
    have hb : B.proj 1 ∈ B.union := B.mem_union (B.algebraic.e_mem 0)
    show D.vecTr 1 - D.vecTr (D.rep (A.pure B ha (one_mem _))) -
      D.vecTr (D.rep (A.pure B (one_mem _) hb)) + D.vecTr (D.rep (A.pure B ha hb)) ≠ 0
    have h1 : D.vecTr 1 = 1 := hT.isAlgebraic.tr_one
    have h2 : D.vecTr (D.rep (A.pure B ha (one_mem _))) = A.tr (A.proj 1) := by
      refine (vecTr_rep_pure A B _ _).trans ?_
      rw [B.algebraic.tr_one, mul_one]
    have h3 : D.vecTr (D.rep (A.pure B (one_mem _) hb)) = B.tr (B.proj 1) := by
      refine (vecTr_rep_pure A B _ _).trans ?_
      rw [A.algebraic.tr_one, one_mul]
    have h4 : D.vecTr (D.rep (A.pure B ha hb)) = A.tr (A.proj 1) * B.tr (B.proj 1) :=
      vecTr_rep_pure A B _ _
    intro h
    have h0 : 1 - A.tr (A.proj 1) - B.tr (B.proj 1) + A.tr (A.proj 1) * B.tr (B.proj 1) = 0 :=
      (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) h1 h2) h3) h4).symm.trans h
    exact mul_ne_zero (sub_ne_zero.2 hA.symm) (sub_ne_zero.2 hB.symm)
      ((by ring : (1 - A.tr (A.proj 1)) * (1 - B.tr (B.proj 1)) = _).trans h0)

/-- **Projections of the weight of the Jones projections in a tensor product** whose first factor
has index two. -/
theorem exists_unitProjection_tensor {P Q : VonNeumannAlgebra (A.tensorData B).Space}
    (hT : IsJonesTower P Q ((A.tensorData B).level (A.tensorLevel B))
      ((A.tensorData B).jonesProj (A.tensorProj B)) (A.tensorData B).vecTr)
    (hA : A.tr (A.proj 1) = 1 / 2) (i : ℕ) :
    ∃ p ∈ relativeCommutant ((A.tensorData B).level (A.tensorLevel B) i)
      ((A.tensorData B).level (A.tensorLevel B) (i + 2)), IsStarProjection p ∧
      p ≠ (A.tensorData B).jonesProj (A.tensorProj B) (i + 1) ∧
      (A.tensorData B).vecTr p =
        (A.tensorData B).vecTr ((A.tensorData B).jonesProj (A.tensorProj B) 1) := by
  set D := A.tensorData B
  have hA1 : A.proj (i + 1) ∈ A.level (i + 2) := A.algebraic.e_mem i
  have hB1 : B.proj (i + 1) ∈ B.level (i + 2) := B.algebraic.e_mem i
  have hmem := rep_pure_mem_relativeCommutant A B (sub_mem (one_mem _) hA1) hB1
    (fun a ha => by rw [sub_mul, mul_sub, one_mul, mul_one, A.algebraic.e_commute i ha])
    (fun b hb => B.algebraic.e_commute i hb)
  refine ⟨_, hmem, ⟨?_, ?_⟩, fun h => hT.isAlgebraic.e_ne_zero i ?_, ?_⟩
  · refine (rep_pure_mul A B _ _ _ _).trans (congrArg D.rep (Subtype.ext ?_))
    show opTensor _ _ = opTensor _ _
    rw [(IsIdempotentElem.one_sub (A.algebraic.e_mul_self i)).eq, B.algebraic.e_mul_self i]
  · refine ((D.rep_star _).symm).trans (congrArg D.rep (Subtype.ext ?_))
    show star (opTensor _ _) = opTensor _ _
    rw [star_opTensor, star_sub, star_one, A.algebraic.star_e i, B.algebraic.star_e i]
  · have h1 : D.jonesProj (A.tensorProj B) (i + 1) * D.jonesProj (A.tensorProj B) (i + 1) = 0 := by
      nth_rw 1 [← h]
      rw [TracialData.jonesProj_succ, ← TracialData.rep_mul]
      refine (congrArg D.rep (Subtype.ext ?_)).trans ((D.rep_smul 0 1).trans (zero_smul ℂ _))
      show opTensor _ _ * opTensor _ _ = _
      rw [opTensor_mul, sub_mul, one_mul, A.algebraic.e_mul_self i, sub_self, zero_smul,
        ← zero_smul ℂ (1 : E →L[ℂ] E), opTensor_smul_left, zero_smul]
      rfl
    exact (hT.isAlgebraic.e_mul_self i).symm.trans h1
  · rw [vecTr_rep_pure, TracialData.jonesProj_succ]
    refine Eq.trans ?_ (vecTr_rep_pure A B _ _).symm
    rw [map_sub, A.algebraic.tr_one, A.algebraic.tr_e i, B.algebraic.tr_e i, hA]
    ring

/-- **The tensor product differs from free compositions.** Irreducible inclusions of indices
`r, s > 1` have a tensor product that is irreducible of index `r * s`, not Temperley–Lieb–Jones,
and that shares its standard invariant with no free composition with loop values `a ≠ b` for
which `b²` is one of `r`, `s`. Its boxes `A 0 2` have dimension at least four; for `r = 2` every
`A i (i + 2)` has a projection of the weight of a Jones projection other than that. -/
theorem exists_tensorModel {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} {H' : Type u} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {N' M' : VonNeumannAlgebra H'}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hirr : IsIrreducible N M)
    (hN' : N'.IsIIOneFactor) (hM' : M'.IsIIOneFactor) (hirr' : IsIrreducible N' M') {r s : ℝ}
    (hr : 1 < r) (hs : 1 < s) (hidx : jonesIndex N M = ENNReal.ofReal r)
    (hidx' : jonesIndex N' M' = ENNReal.ofReal s) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (P Q : VonNeumannAlgebra K), P.IsIIOneFactor ∧ Q.IsIIOneFactor ∧ IsIrreducible P Q ∧
        jonesIndex P Q = ENNReal.ofReal (r * s) ∧ ¬ IsTemperleyLiebJones P Q ∧
        (∀ (L : Type v) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
          (R S : VonNeumannAlgebra L) (a b : ℝ), 1 < a → 1 < b → a ≠ b → b ^ 2 = r ∨ b ^ 2 = s →
          FreeComposition.IsFreeComposition a b R S →
          ¬ HaveIsomorphicStandardInvariants R S P Q) ∧
        ∀ (𝔄 : Type w) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
          (G : CommutingSquareLattice 𝔄), IsStandardInvariant P Q G →
            4 ≤ Module.finrank ℂ (G.alg 0 2) ∧ (r = 2 → ∀ i, HasUnitProjection G i) := by
  obtain ⟨E, _, _, _, A, hA, hAf, hAi, hAc⟩ :=
    exists_vectorTower hN hM hirr (by linarith) hidx
  obtain ⟨F, _, _, _, B, hB, hBf, -, hBc⟩ :=
    exists_vectorTower hN' hM' hirr' (by linarith) hidx'
  have hT := A.isJonesTower_tensor B hAf hBf hAi
  -- a projection of the second level, its trace and its product with the Jones projection
  have key : ∀ (p : E →L[ℂ] E) (q : F →L[ℂ] F) (hp : p ∈ A.level (0 + 2))
      (hq : q ∈ B.level (0 + 2)),
      (∀ a ∈ A.level 0, p * a = a * p) → (∀ b ∈ B.level 0, q * b = b * q) → p * p = p → q * q = q →
      p * A.proj 1 = A.proj 1 → q * B.proj 1 = B.proj 1 →
      ∀ t : ℂ, A.tr p * B.tr q = t →
      ∃ f ∈ relativeCommutant ((A.tensorData B).level (A.tensorLevel B) 0)
          ((A.tensorData B).level (A.tensorLevel B) 2),
        f * f = f ∧ f * (A.tensorData B).jonesProj (A.tensorProj B) 1 =
          (A.tensorData B).jonesProj (A.tensorProj B) 1 ∧ (A.tensorData B).vecTr f = t := by
    intro p q hp hq hp0 hq0 hpp hqq hpe hqe t ht
    refine ⟨_, rep_pure_mem_relativeCommutant A B hp hq hp0 hq0, ?_, ?_, ?_⟩
    · rw [← TracialData.rep_mul]
      refine congrArg (A.tensorData B).rep (Subtype.ext ?_)
      show opTensor p q * opTensor p q = opTensor p q
      rw [opTensor_mul, hpp, hqq]
    · rw [TracialData.jonesProj_succ, ← TracialData.rep_mul]
      refine congrArg (A.tensorData B).rep (Subtype.ext ?_)
      show opTensor p q * opTensor (A.proj 1) (B.proj 1) = opTensor (A.proj 1) (B.proj 1)
      rw [opTensor_mul, hpe, hqe]
    · rw [TracialData.vecTr_apply, TracialData.inner_Ω_rep, A.tensorData_tr B]
      show ⟪_, opTensor p q _⟫_ℂ = _
      rw [A.inner_opTensor, ht]
  obtain ⟨f, hf, hff, hfe, hft⟩ := key (A.proj 1) 1 (A.algebraic.e_mem 0) (one_mem _)
    (fun a ha => A.algebraic.e_commute 0 ha) (fun b _ => by rw [one_mul, mul_one])
    (A.algebraic.e_mul_self 0) (one_mul 1) (A.algebraic.e_mul_self 0) (one_mul _) _ rfl
  obtain ⟨g, hg, hgg, hge, hgt⟩ := key 1 (B.proj 1) (one_mem _) (B.algebraic.e_mem 0)
    (fun a _ => by rw [one_mul, mul_one]) (fun b hb => B.algebraic.e_commute 0 hb)
    (one_mul 1) (B.algebraic.e_mul_self 0) (one_mul _) (B.algebraic.e_mul_self 0) _ rfl
  rw [hA, B.algebraic.tr_one, mul_one] at hft
  rw [hB, A.algebraic.tr_one, one_mul] at hgt
  have hindex : jonesIndex ((A.tensorData B).subAlg (A.tensorLevel B 0))
      ((A.tensorData B).subAlg (A.tensorLevel B 1)) = ENNReal.ofReal (r * s) := by
    rw [hT.jonesIndex_eq, TracialData.jonesProj_succ, TracialData.vecTr_apply,
      TracialData.inner_Ω_rep, A.tensorData_tr B, A.coe_tensorProj, A.inner_opTensor, hA, hB,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_inv, inv_inv, inv_inv]
  have hte : (A.tensorData B).vecTr ((A.tensorData B).jonesProj (A.tensorProj B) 1) =
      (((r * s)⁻¹ : ℝ) : ℂ) := by
    rw [TracialData.jonesProj_succ, TracialData.vecTr_apply, TracialData.inner_Ω_rep,
      A.tensorData_tr B, A.coe_tensorProj, A.inner_opTensor, hA, hB, ← Complex.ofReal_mul, mul_inv]
  have hfour := four_le_finrank_tensor A B hT
    (by rw [hA, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
        exact (inv_lt_one_of_one_lt₀ hr).ne)
    (by rw [hB, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
        exact (inv_lt_one_of_one_lt₀ hs).ne)
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, _, hT.isIIOneFactor_fst,
    hT.isIIOneFactor_snd, A.isIrreducible_tensor B hAc hBc, hindex,
    not_isTemperleyLiebJones_of_projection hT hf hff hfe (fun h => ?_) (fun h => ?_), ?_, ?_⟩
  · rw [h, hte, Complex.ofReal_inj, inv_inj] at hft
    linarith [mul_lt_mul_of_pos_left hs (one_pos.trans hr)]
  · rw [h, hT.isAlgebraic.tr_one, ← Complex.ofReal_one, Complex.ofReal_inj] at hft
    exact (inv_lt_one_of_one_lt₀ hr).ne' hft
  rotate_left
  · intro 𝔄 _ _ _ _ G hG
    have hiso := standardInvariant_isomorphic
      (isStandardInvariant_towerLattice.{u, u} hT) hG
    refine ⟨?_, fun h2 i => HasUnitProjection.of_isomorphic ?_ hiso⟩
    · obtain ⟨φ⟩ := boxEquiv_of_isomorphic hiso 0 2
      rw [← φ.toLinearEquiv.finrank_eq]
      exact hfour.trans (Tower.latticeAlgEquiv hT.isAlgebraic 0 2).finrank_eq.ge
    · exact (hasUnitProjection_lattice_iff hT i).2
        (exists_unitProjection_tensor A B hT (by rw [hA, h2]; norm_num) i)
  intro L _ _ _ R S a b ha hb hab hbr hfree hiso
  refine hab (FreeComposition.eq_of_swapped_trace ha hb ?_)
  rcases hbr with hbr | hbr <;> rw [hbr]
  · rw [← hft]
    exact hfree.tr_mem_of_idempotent (one_pos.trans ha) (one_pos.trans hb) hT hiso hf hff hfe
  · rw [← hgt]
    exact hfree.tr_mem_of_idempotent (one_pos.trans ha) (one_pos.trans hb) hT hiso hg hgg hge

/-- **`A₃ ⊗ A₄`**: irreducible of index `3 + √5` in `(5, 21/4]`, not Temperley–Lieb–Jones, and not
a free composition in either order. -/
theorem exists_tensorModel_three_add_sqrt_five :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (P Q : VonNeumannAlgebra K), P.IsIIOneFactor ∧ Q.IsIIOneFactor ∧ IsIrreducible P Q ∧
        jonesIndex P Q = ENNReal.ofReal (3 + √5) ∧ 5 < jonesIndex P Q ∧
        jonesIndex P Q ≤ ENNReal.ofReal (21 / 4) ∧ ¬ IsTemperleyLiebJones P Q ∧
        (∀ (L : Type v) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
          (R S : VonNeumannAlgebra L) (a b : ℝ),
          a = √2 ∧ b = Real.goldenRatio ∨ a = Real.goldenRatio ∧ b = √2 →
          FreeComposition.IsFreeComposition a b R S →
          ¬ HaveIsomorphicStandardInvariants R S P Q) ∧
        ∀ (𝔄 : Type w) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
          (G : CommutingSquareLattice 𝔄), IsStandardInvariant P Q G →
            4 ≤ Module.finrank ℂ (G.alg 0 2) ∧ ∀ i, HasUnitProjection G i := by
  obtain ⟨⟨H₁, _, _, _, N₁, M₁, hN₁, hM₁, hi₁, h₁⟩, H₂, _, _, _, N₂, M₂, hN₂, hM₂, hi₂, h₂⟩ :=
    FreeComposition.exists_irreducible_two_and_golden.{u}
  have h2 : 1 < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hφ := Real.one_lt_goldenRatio
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5lo : 2 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5hi : √5 ≤ 9 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  obtain ⟨K, i₁, i₂, i₃, P, Q, hP, hQ, hirr, hidx, hT, hsep, hbox⟩ :=
    exists_tensorModel.{u, v, w} hN₁ hM₁ hi₁ hN₂ hM₂ hi₂ (one_lt_pow₀ h2 two_ne_zero)
      (one_lt_pow₀ hφ two_ne_zero) h₁ h₂
  rw [show √2 ^ 2 * Real.goldenRatio ^ 2 = 3 + √5 by
    rw [Real.sq_sqrt two_pos.le, Real.goldenRatio]; linear_combination (1 / 2) * h5] at hidx
  refine ⟨K, i₁, i₂, i₃, P, Q, hP, hQ, hirr, hidx, ?_, ?_, hT,
    fun L _ _ _ R S a b hab => ?_, fun 𝔄 _ _ _ _ G hG =>
      ⟨(hbox 𝔄 G hG).1, (hbox 𝔄 G hG).2 (Real.sq_sqrt two_pos.le)⟩⟩
  · rw [hidx, show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
      ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  · rw [hidx]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hne : √2 ≠ Real.goldenRatio := fun h => by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [h, Real.goldenRatio_sq] at this
    linarith
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hsep L R S _ _ h2 hφ hne (Or.inr rfl)
  · exact hsep L R S _ _ hφ h2 hne.symm (Or.inl rfl)

end FarTopology.Subfactor
