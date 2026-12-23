import Canon.BraidRep.Basic
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.CorepIso
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Generated
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.QParameter
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.TLPair
import Canon.Published.FreeOrthogonal.IrreducibleCorep
import Canon.Published.FreeOrthogonal.IrreducibleSubspace.Sanity

/-!
# Sanity checks for the irreducible corepresentations

The corepresentation `U_k` is a subobject of the `k`-th tensor power of the fundamental
corepresentation, embedded as the irreducible subspace; `U_0` is trivial and `U_1` is the
fundamental corepresentation.  For an admissible matrix of size at least `2` the `U_k` are
irreducible, no two of them are isomorphic, and every irreducible corepresentation is isomorphic to
one of them.
-/

namespace Published.FreeOrthogonal

open CategoryTheory MonoidalCategory Matrix CompactMatrixQuantumGroup UnitaryCorep Function

variable {n : ℕ}

theorem dim_irreducibleCorep_zero (F : GL (Fin n) ℂ) : (irreducibleCorep F 0).dim = 1 :=
  irreducibleDim_zero _

theorem dim_irreducibleCorep_one (F : GL (Fin n) ℂ) : (irreducibleCorep F 1).dim = n :=
  irreducibleDim_one _

theorem dim_irreducibleCorep_two [NeZero n] (F : GL (Fin n) ℂ) :
    (irreducibleCorep F 2).dim = n ^ 2 - 1 :=
  irreducibleDim_two _ F.ne_zero

/-- The tensor powers of the fundamental corepresentation act on words by ordered products. -/
theorem exists_equiv_tensorPow (G : CompactMatrixQuantumGroup.{0} n) (k : ℕ) :
    ∃ e : (Fin k → Fin n) ≃ Fin (BraidRep.tensorPow (fundamental G) k).dim, ∀ a b,
      (BraidRep.tensorPow (fundamental G) k).mat (e a) (e b) =
        (List.ofFn fun l => G.fund (a l) (b l)).prod := by
  induction k with
  | zero =>
    refine ⟨Equiv.ofUnique (Fin 0 → Fin n) (Fin 1), fun a b => ?_⟩
    rw [List.ofFn_zero, List.prod_nil, Subsingleton.elim b a]
    exact Matrix.one_apply_eq _
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(Fin.consEquiv fun _ => Fin n).symm.trans
      (((Equiv.refl _).prodCongr e).trans finProdFinEquiv), fun a b => ?_⟩
    rw [List.ofFn_succ, List.prod_cons]
    refine (finKron_apply _ _ _ _ _ _).trans (congrArg _ ?_)
    exact he _ _

/-- The isometry onto the irreducible subspace is an intertwiner into the tensor power. -/
theorem exists_hom_tensorPow (F : GL (Fin n) ℂ) (k : ℕ) :
    ∃ e : (Fin k → Fin n) ≃ Fin (BraidRep.tensorPow (fundamental (freeOrthogonal F)) k).dim,
      (∀ a b, (BraidRep.tensorPow (fundamental (freeOrthogonal F)) k).mat (e a) (e b) =
        (List.ofFn fun l => (freeOrthogonal F).fund (a l) (b l)).prod) ∧
      ∃ T : irreducibleCorep F k ⟶ BraidRep.tensorPow (fundamental (freeOrthogonal F)) k,
        ∀ a p, Hom.matrix T (e a) p =
          irreducibleEmbedding F.val k (EuclideanSpace.single p 1) a := by
  obtain ⟨e, he⟩ := exists_equiv_tensorPow (freeOrthogonal F) k
  have h : FreeOrth.wordPow (freeOrthogonal F).fund k =
      (BraidRep.tensorPow (fundamental (freeOrthogonal F)) k).mat.submatrix e e :=
    Matrix.ext fun a b => (he a b).symm
  have h' := FreeOrth.submatrix_mem_intertwiners (Equiv.refl _) e.symm
    (irreducibleFrame_mem_intertwiners F k)
  rw [h, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h'
  exact ⟨e, he, ⟨_, h'⟩, fun a p => congrArg (irreducibleFrame F.val k · p) (e.symm_apply_apply a)⟩

/-- The embedding into the tensor power is an isomorphism if the dimensions agree. -/
theorem nonempty_iso_tensorPow (F : GL (Fin n) ℂ) (k : ℕ)
    (h : irreducibleDim F.val k = n ^ k) :
    Nonempty (irreducibleCorep F k ≅ BraidRep.tensorPow (fundamental (freeOrthogonal F)) k) := by
  obtain ⟨e, -, T, hT⟩ := exists_hom_tensorPow F k
  have h1 : ((irreducibleFrame F.val k).submatrix e.symm id)ᴴ *
      (irreducibleFrame F.val k).submatrix e.symm id = 1 := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_mul_irreducibleFrame]
    exact submatrix_one_equiv (Equiv.refl _)
  have h2 : Hom.matrix T = (irreducibleFrame F.val k).submatrix e.symm id :=
    Matrix.ext fun a p => by
      obtain ⟨a, rfl⟩ := e.surjective a
      exact (hT a p).trans (congrArg (irreducibleFrame F.val k · p) (e.symm_apply_apply a).symm)
  have h3 := (mul_eq_one_comm_of_card_eq _ _ _ (by
    rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, h])).1 h1
  rw [← h2] at h1 h3
  exact ⟨FreeOrth.isoOfUnitary (Hom.matrix T) T.2 h1 h3⟩

/-- The `0`-th irreducible corepresentation is the trivial one. -/
theorem nonempty_irreducibleCorep_zero_iso (F : GL (Fin n) ℂ) :
    Nonempty (irreducibleCorep F 0 ≅ 𝟙_ (UnitaryCorep (freeOrthogonal F))) :=
  nonempty_iso_tensorPow F 0 (irreducibleDim_zero _)

/-- The first irreducible corepresentation is the fundamental one. -/
theorem nonempty_irreducibleCorep_one_iso (F : GL (Fin n) ℂ) :
    Nonempty (irreducibleCorep F 1 ≅ fundamental (freeOrthogonal F)) :=
  (nonempty_iso_tensorPow F 1 ((irreducibleDim_one _).trans (pow_one n).symm)).map (· ≪≫ ρ_ _)

/-- A quadratic form in at least two variables over `ℂ` has a nontrivial zero. -/
theorem exists_ne_zero_sum_eq_zero (hn : 2 ≤ n) (B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ x : Fin n → ℂ, x ≠ 0 ∧ ∑ a, ∑ b, B a b * (x a * x b) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  by_cases h : B 0 0 = 0
  · exact ⟨Pi.single 0 1, by simp, by simp [Pi.single_apply, h]⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim (B 0 0) (B 0 1 + B 1 0) (B 1 1))
    (n := 2) two_pos
  obtain ⟨y, hy⟩ := exists_quadratic_eq_zero h ⟨s, by rw [← hs, sq]⟩
  refine ⟨Pi.single 0 y + Pi.single 1 1, fun h0 => ?_, ?_⟩
  · simpa using congrFun h0 1
  · rw [← hy]
    simp [Pi.single_apply, Finset.sum_add_distrib, mul_add, add_mul]
    ring

/-- The irreducible subspaces are not zero, as they contain powers of a vector. -/
theorem irreducibleDim_ne_zero (hn : 2 ≤ n) (F : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    irreducibleDim F k ≠ 0 := by
  obtain ⟨x, hx, h⟩ := exists_ne_zero_sum_eq_zero hn (Matrix.of fun a b => star (F b a))
  obtain ⟨c, hc⟩ := ne_iff.1 hx
  have hv : WithLp.toLp 2 (fun w : Fin k → Fin n => ∏ l, x (w l)) ∈ irreducibleSubspace F k := by
    intro i j hij w
    have hne : i ∈ Finset.univ \ {j} := by simp [Fin.ext_iff]; omega
    have h' (a b : Fin n) : ∏ l, x (update (update w i a) j b l) =
        x a * x b * ∏ l ∈ (Finset.univ \ {j}) \ {i}, x (w l) := by
      have e (l : Fin k) : x (update (update w i a) j b l) =
          update (update (fun l => x (w l)) i (x a)) j (x b) l := by
        simp only [update_apply, apply_ite x]
      simp only [e, Finset.prod_update_of_mem (Finset.mem_univ j), Finset.prod_update_of_mem hne]
      ring
    simp only [h', ← mul_assoc, ← Finset.sum_mul]
    simp only [mul_assoc] at h ⊢
    exact mul_eq_zero_of_left h _
  intro h0
  rw [Submodule.finrank_eq_zero.1 h0, Submodule.mem_bot] at hv
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin k → Fin n) => v fun _ => c) hv
  exact pow_ne_zero k hc (by simpa using h1)

section Kernel

variable {F : Matrix (Fin n) (Fin n) ℂ} {D : FreeOrth.CupData n} {z : ℂ}

/-- The contractions vanish on the irreducible subspace. -/
theorem conjTranspose_cupAt_mul (hD : D.mat = z • Fᵀ) {k : ℕ} (i : Fin (k + 1)) :
    (D.cupAt i)ᴴ * irreducibleFrame F (k + 2) = 0 := by
  ext J p
  rw [FreeOrth.CupData.capAt_mul_apply, Matrix.zero_apply]
  rcases isEmpty_or_nonempty (Fin n) with _ | ⟨⟨c⟩⟩
  · simp
  have e (a b : Fin n) : update (update (FreeOrth.CupData.ins i J c c) ⟨i, by omega⟩ a)
      ⟨i + 1, by omega⟩ b = FreeOrth.CupData.ins i J a b := by
    funext l
    simp only [update_apply, Fin.ext_iff, FreeOrth.CupData.ins]
    split_ifs <;> first | rfl | omega
  have h := irreducibleFrame_mem F (k + 2) p ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl
    (FreeOrth.CupData.ins i J c c)
  simp only [e] at h
  simp only [hD, Matrix.smul_apply, transpose_apply, smul_eq_mul, star_mul', mul_assoc,
    ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ h

/-- A chain of insertions is the identity, or the contraction with the irreducible subspace kills
it. -/
theorem conjTranspose_mul_of_upChain (hD : D.mat = z • Fᵀ) {j k : ℕ} {u u' : FreeOrth.TMat n j k}
    (h : FreeOrth.UpChain D D j u u') :
    (irreducibleFrame F k)ᴴ * u = 0 ∨ ∃ h : j = k, u = FreeOrth.castM rfl h 1 := by
  cases h with
  | refl => exact .inr ⟨rfl, rfl⟩
  | step i _ =>
    rw [← Matrix.mul_assoc, ← conjTranspose_conjTranspose (D.cupAt i), ← conjTranspose_mul,
      conjTranspose_cupAt_mul hD, conjTranspose_zero, Matrix.zero_mul]
    exact .inl rfl

/-- Intertwiners from a lower tensor power vanish on the irreducible subspace. -/
theorem conjTranspose_mul_of_mem_TL (hD : D.mat = z • Fᵀ) {r k : ℕ} (hr : r < k)
    {T : FreeOrth.TMat n r k} (hT : T ∈ FreeOrth.TL D r k) : (irreducibleFrame F k)ᴴ * T = 0 := by
  suffices H : ∀ a ∈ FreeOrth.NF D D r k, (irreducibleFrame F k)ᴴ * a.1 = 0 from
    H (T, T) (FreeOrth.TLPair.mem_NF rfl hT)
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j, z, u, u', v, v', hu, hv, e, -⟩ := ha
    obtain h | ⟨rfl, -⟩ := conjTranspose_mul_of_upChain hD hu
    · rw [e, Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.zero_mul, smul_zero]
    · exact absurd hv.le (not_le.2 hr)
  | zero => exact Matrix.mul_zero _
  | add a c _ _ ha hc => rw [Prod.fst_add, Matrix.mul_add, ha, hc, add_zero]
  | smul r a _ ha => rw [Prod.smul_fst, Matrix.mul_smul, ha, smul_zero]

/-- The compression of a Temperley–Lieb operator to the irreducible subspace is a scalar. -/
theorem exists_compress_eq_smul_one (hD : D.mat = z • Fᵀ) {k : ℕ}
    {T : FreeOrth.TMat n k k} (hT : T ∈ FreeOrth.TL D k k) :
    ∃ c : ℂ, (irreducibleFrame F k)ᴴ * T * irreducibleFrame F k = c • 1 := by
  suffices H : ∀ a ∈ FreeOrth.NF D D k k,
      ∃ c : ℂ, (irreducibleFrame F k)ᴴ * a.1 * irreducibleFrame F k = c • 1 from
    H (T, T) (FreeOrth.TLPair.mem_NF rfl hT)
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j, z, u, u', v, v', hu, hv, e, -⟩ := ha
    obtain h | ⟨rfl, hu⟩ := conjTranspose_mul_of_upChain hD hu
    · exact ⟨0, by rw [e, Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.zero_mul, smul_zero,
        Matrix.zero_mul, zero_smul]⟩
    obtain h | ⟨_, hv'⟩ := conjTranspose_mul_of_upChain hD hv
    · refine ⟨0, ?_⟩
      have h' := congrArg conjTranspose h
      rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h'
      rw [e, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc, h', Matrix.mul_zero, smul_zero,
        Matrix.mul_zero, zero_smul]
    · refine ⟨z, ?_⟩
      rw [e, hu, hv', FreeOrth.castM_rfl, conjTranspose_one, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, conjTranspose_mul_irreducibleFrame]
  | zero => exact ⟨0, by simp⟩
  | add a c _ _ ha hc =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hc
    exact ⟨x + y, by rw [Prod.fst_add, Matrix.mul_add, Matrix.add_mul, hx, hy, add_smul]⟩
  | smul r a _ ha =>
    obtain ⟨x, hx⟩ := ha
    exact ⟨r * x, by rw [Prod.smul_fst, Matrix.mul_smul, Matrix.smul_mul, hx, smul_smul]⟩

end Kernel

theorem conjTranspose_mul_irreducibleFrame_mul (F : Matrix (Fin n) (Fin n) ℂ) (k : ℕ)
    {κ : Type*} (M : Matrix (Fin (irreducibleDim F k)) κ ℂ) :
    (irreducibleFrame F k)ᴴ * (irreducibleFrame F k * M) = M := by
  rw [← Matrix.mul_assoc, conjTranspose_mul_irreducibleFrame, Matrix.one_mul]

section Irreducible

variable {F : GL (Fin n) ℂ} {c : ℝ}

/-- The intertwiners between the tensor powers are Temperley–Lieb operators. -/
theorem exists_isTLModel [NeZero n] (hF : IsAdmissibleParameter F c) :
    ∃ (D : FreeOrth.CupData n) (z : ℂ), z ≠ 0 ∧ D.mat = z • F.valᵀ ∧
      FreeOrth.IsTLModel D (freeOrthogonal F).fund := by
  have hc := FreeOrth.ne_zero_of_mul_conj ((isUnit_iff_isUnit_det _).1 F.isUnit) hF
  obtain ⟨z, hz, hD⟩ := FreeOrth.CupData.exists_ofAdmissible_mat F.val c hc hF
  exact ⟨_, z, hz, hD, FreeOrth.isTLModel_freeOrthogonal hc hz hF hD⟩

/-- The corepresentations `U_k` are irreducible. -/
theorem isIrreducible_irreducibleCorep (hn : 2 ≤ n) (hF : IsAdmissibleParameter F c) (k : ℕ) :
    (irreducibleCorep F k).IsIrreducible := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨D, z, -, hD, hM⟩ := exists_isTLModel hF
  refine ⟨irreducibleDim_ne_zero hn F.val k, fun f => ?_⟩
  have hV := irreducibleFrame_mem_intertwiners F k
  have hV' := FreeOrth.conjTranspose_mem_intertwiners (irreducibleCorep F k).mat_mem_unitary
    (FreeOrth.wordPow_mem_unitary _ hM.unitary _) hV
  obtain ⟨a, ha⟩ := exists_compress_eq_smul_one hD (hM.intertwiners_le k k
    (FreeOrth.mul_mem_intertwiners (FreeOrth.mul_mem_intertwiners hV f.2) hV'))
  have h (M : Matrix (Fin (irreducibleDim F.val k)) (Fin (irreducibleDim F.val k)) ℂ) :
      (irreducibleFrame F.val k)ᴴ * (irreducibleFrame F.val k * M * (irreducibleFrame F.val k)ᴴ) *
        irreducibleFrame F.val k = M := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ (irreducibleFrame F.val k),
      conjTranspose_mul_irreducibleFrame, Matrix.mul_one, conjTranspose_mul_irreducibleFrame_mul]
  exact ⟨a, hom_ext ((h f.1).symm.trans ha)⟩

/-- There are no intertwiners from a lower tensor power to `U_k`. -/
theorem eq_zero_of_mem_intertwiners [NeZero n] (hF : IsAdmissibleParameter F c) {r k : ℕ}
    (hr : r < k) {T : Matrix (Fin (irreducibleDim F.val k)) (Fin r → Fin n) ℂ}
    (hT : T ∈ FreeOrth.intertwiners (FreeOrth.wordPow (freeOrthogonal F).fund r)
      (irreducibleCorep F k).mat) : T = 0 := by
  obtain ⟨D, z, -, hD, hM⟩ := exists_isTLModel hF
  have h := conjTranspose_mul_of_mem_TL hD hr (hM.intertwiners_le r k
    (FreeOrth.mul_mem_intertwiners (irreducibleFrame_mem_intertwiners F k) hT))
  exact (conjTranspose_mul_irreducibleFrame_mul F.val k T).symm.trans h

/-- Different indices give corepresentations that are not isomorphic. -/
theorem nonempty_irreducibleCorep_iso_iff (hn : 2 ≤ n) (hF : IsAdmissibleParameter F c) {k l : ℕ} :
    Nonempty (irreducibleCorep F k ≅ irreducibleCorep F l) ↔ k = l := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hf
    wlog h : k < l generalizing k l
    · rcases (not_lt.1 h).eq_or_lt with h | h
      exacts [h.symm, (this (hf.map Iso.symm) h).symm]
    obtain ⟨f⟩ := hf
    have hV := FreeOrth.conjTranspose_mem_intertwiners (irreducibleCorep F k).mat_mem_unitary
      (FreeOrth.IsCorepMat.wordPow k).unitary (irreducibleFrame_mem_intertwiners F k)
    have h0 := eq_zero_of_mem_intertwiners hF h (FreeOrth.mul_mem_intertwiners f.hom.2 hV)
    have h1 (M : Matrix (Fin (irreducibleDim F.val l)) (Fin (irreducibleDim F.val k)) ℂ)
        (hM : M * (irreducibleFrame F.val k)ᴴ = 0) : M = 0 := by
      rw [← Matrix.mul_one M, ← conjTranspose_mul_irreducibleFrame, ← Matrix.mul_assoc, hM,
        Matrix.zero_mul]
    have h2 : f.hom = 0 := hom_ext (h1 _ h0)
    have h3 := congrArg Hom.matrix (f.hom_inv_id.symm.trans (by rw [h2, Limits.zero_comp]))
    exact absurd (congrFun (congrFun h3 ⟨0, Nat.pos_of_ne_zero (irreducibleDim_ne_zero hn _ k)⟩)
      ⟨0, Nat.pos_of_ne_zero (irreducibleDim_ne_zero hn _ k)⟩) (by simp)
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- A matrix that all insertions kill factors through the irreducible subspace. -/
theorem mul_irreducibleFrame_ne_zero {D : FreeOrth.CupData n} {z : ℂ} (hz : z ≠ 0)
    (hD : D.mat = z • F.valᵀ) {ι : Type*} {k : ℕ} {T : Matrix ι (Fin k → Fin n) ℂ} (hT : T ≠ 0)
    (h : ∀ m (hm : k = m + 2) (i : Fin (m + 1)), T * FreeOrth.castM rfl hm.symm (D.cupAt i) = 0) :
    T * irreducibleFrame F.val k ≠ 0 := by
  intro h0
  have key : irreducibleFrame F.val k * (irreducibleFrame F.val k)ᴴ * Tᴴ = Tᴴ := by
    ext I p
    refine (Matrix.mul_apply ..).trans
      (sum_irreducibleFrame_smul (fun I => Tᴴ I p) (fun i j hij w => ?_) I)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have h1 := congrFun (congrFun (congrArg conjTranspose (h m rfl ⟨i, by omega⟩))
      fun l => w (FreeOrth.CupData.skip i l)) p
    rw [FreeOrth.castM_rfl, conjTranspose_mul, FreeOrth.CupData.capAt_mul_apply] at h1
    have e (a b : Fin n) : FreeOrth.CupData.ins ⟨i, by omega⟩
        (fun l => w (FreeOrth.CupData.skip i l)) a b = update (update w i a) j b := by
      funext l
      have := l.isLt
      simp only [FreeOrth.CupData.ins, FreeOrth.CupData.skip, update_apply, Fin.ext_iff, ← hij]
      grind
    simp only [e, hD, Matrix.smul_apply, transpose_apply, smul_eq_mul, star_mul', mul_assoc,
      ← Finset.mul_sum] at h1
    simpa [hz] using h1
  refine hT (conjTranspose_eq_zero.1 ?_)
  rw [← key, Matrix.mul_assoc, ← conjTranspose_mul, h0, conjTranspose_zero, Matrix.mul_zero]

/-- Every irreducible corepresentation is one of the `U_k`. -/
theorem exists_iso_irreducibleCorep (hn : 2 ≤ n) (hF : IsAdmissibleParameter F c)
    {V : UnitaryCorep (freeOrthogonal F)} (hV : V.IsIrreducible) :
    ∃ k, Nonempty (V ≅ irreducibleCorep F k) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hc := FreeOrth.ne_zero_of_mul_conj ((isUnit_iff_isUnit_det _).1 F.isUnit) hF
  obtain ⟨z, hz, hD⟩ := FreeOrth.CupData.exists_ofAdmissible_mat F.val c hc hF
  have hM := FreeOrth.isTLModel_freeOrthogonal hc hz hF hD
  have hex : ∃ k, ∃ T ∈ FreeOrth.intertwiners (FreeOrth.wordPow (freeOrthogonal F).fund k) V.mat,
      T ≠ 0 := by
    obtain ⟨m, f, T, hT, hsum⟩ := FreeOrth.isGenerated_wordPow_freeOrthogonal hc hz hF hD
      V.mat_mem_unitary V.comul_mat
    by_contra! h
    have : Nonempty (Fin V.dim) := ⟨⟨0, Nat.pos_of_ne_zero hV.1⟩⟩
    refine one_ne_zero (α := Matrix (Fin V.dim) (Fin V.dim) ℂ) (hsum.symm.trans ?_)
    exact Finset.sum_eq_zero fun a _ => by rw [h _ _ (hT a), Matrix.zero_mul]
  obtain ⟨T, hT, hT0⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_⟩
  have h1 := mul_irreducibleFrame_ne_zero hz hD hT0 fun m hm i => by
    by_contra h
    exact Nat.find_min hex (show m < Nat.find hex by omega)
      ⟨_, FreeOrth.mul_mem_intertwiners hT (FreeOrth.castM_mem_intertwiners rfl hm.symm
        (hM.le_intertwiners _ _ (FreeOrth.cupAt_mem_TL _ i))), h⟩
  have hirr {W : UnitaryCorep (freeOrthogonal F)} (hW : W.IsIrreducible) :
      ∀ S ∈ FreeOrth.intertwiners W.mat W.mat, ∃ a : ℂ, S = a • 1 := fun S hS => by
    obtain ⟨a, ha⟩ := hW.2 (homMk S hS)
    exact ⟨a, congrArg Hom.matrix ha⟩
  obtain ⟨U, hU, h2, h3⟩ := FreeOrth.exists_unitary_of_irreducible
    (irreducibleCorep F (Nat.find hex)).mat_mem_unitary V.mat_mem_unitary
    (hirr (isIrreducible_irreducibleCorep hn hF _)) (hirr hV)
    (FreeOrth.mul_mem_intertwiners hT (irreducibleFrame_mem_intertwiners F _)) h1
  exact ⟨(FreeOrth.isoOfUnitary U hU h2 h3).symm⟩

end Irreducible

end Published.FreeOrthogonal
