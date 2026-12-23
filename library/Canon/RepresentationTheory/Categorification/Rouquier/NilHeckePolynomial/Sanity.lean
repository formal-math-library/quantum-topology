import Canon.RepresentationTheory.Categorification.Rouquier.NilHeckePolynomial
import Canon.RingTheory.NilHecke.Idempotent
import Canon.RepresentationTheory.QuantumGroup.ModifiedSLn.SignedSequence
import Canon.RepresentationTheory.Categorification.KLR.Algebra

noncomputable section

open MvPolynomial FreeAlgebra
open scoped Matrix

namespace QuantumGroup

namespace DrinfeldJimbo

variable (𝕜 : Type*) [Field 𝕜]
variable {J : Type*} [Fintype J] [DecidableEq J]
variable (M N L : Matrix J J ℤ)

private lemma K_mul_K (lam rho : J → ℤ) :
    (K lam : DrinfeldJimbo 𝕜 M N L) * K rho = K (lam + rho) := by
  rw [← map_mul]
  exact RingQuot.mkAlgHom_rel (RatFunc 𝕜) (Rel.K_add lam rho)

private lemma K_zero' :
    (K 0 : DrinfeldJimbo 𝕜 M N L) = 1 := by
  have unit_img := map_one (RingQuot.mkAlgHom (RatFunc 𝕜) (Rel 𝕜 M N L))
  refine Eq.trans ?_ unit_img
  exact RingQuot.mkAlgHom_rel (RatFunc 𝕜) Rel.K_zero

/-- Sanity check: the generator `E_j` has degree `α_j`, that is, it lies in `U_{α_j}`. -/
theorem E_mem_rootSpace (j : J) :
    E j ∈ rootSpace 𝕜 M N L (Pi.single j 1) := by
  simp only [Submodule.mem_iInf, rootSpace, LinearMap.comp_apply, LinearMap.mem_eqLocus,
    LinearMap.id_apply, LinearMap.smul_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  intro wt
  have hunit : (K wt : DrinfeldJimbo 𝕜 M N L) * K (-wt) = 1 := by
    rw [K_mul_K, add_neg_cancel, K_zero']
  have hmove : (K wt : DrinfeldJimbo 𝕜 M N L) * E j = ((ratParam 𝕜 ^ (wt ᵥ* N) j :
      (RatFunc 𝕜)ˣ) : RatFunc 𝕜) • (E j * K wt) := by
    rw [← map_mul, ← map_mul, ← map_smul]
    exact RingQuot.mkAlgHom_rel (RatFunc 𝕜) (Rel.K_E wt j)
  rw [← mul_assoc, hmove, smul_mul_assoc, mul_assoc, hunit, mul_one, dotProduct_single, mul_one]

/-- Sanity check: the generator `F_j` has degree `-α_j`, that is, it lies in `U_{-α_j}`. -/
theorem F_mem_rootSpace (j : J) :
    F j ∈ rootSpace 𝕜 M N L (-Pi.single j 1) := by
  simp only [Submodule.mem_iInf, rootSpace, LinearMap.comp_apply, LinearMap.mem_eqLocus,
    LinearMap.id_apply, LinearMap.smul_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  intro wt
  have hunit : (K wt : DrinfeldJimbo 𝕜 M N L) * K (-wt) = 1 := by
    rw [K_mul_K, add_neg_cancel, K_zero']
  have hmove : (K wt : DrinfeldJimbo 𝕜 M N L) * F j = ((ratParam 𝕜 ^ (-(wt ᵥ* N) j) :
      (RatFunc 𝕜)ˣ) : RatFunc 𝕜) • (F j * K wt) := by
    rw [← map_mul, ← map_mul, ← map_smul]
    exact RingQuot.mkAlgHom_rel (RatFunc 𝕜) (Rel.K_F wt j)
  rw [← mul_assoc, hmove, smul_mul_assoc, mul_assoc, hunit, mul_one, dotProduct_neg,
    dotProduct_single, mul_one]

/-- Every Cartan element `K_ρ` is homogeneous of degree `0`. -/
theorem K_mem_rootSpace_zero (rho : J → ℤ) :
    K rho ∈ rootSpace 𝕜 M N L 0 := by
  simp only [Submodule.mem_iInf, rootSpace, LinearMap.comp_apply, LinearMap.mem_eqLocus,
    LinearMap.id_apply, LinearMap.smul_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  intro wt
  rw [dotProduct_zero, zpow_zero, Units.val_one, one_smul, K_mul_K, K_mul_K,
    add_left_comm, add_neg_cancel, add_zero]

/-- Degrees add under multiplication: `U_γ U_δ ⊆ U_{γ+δ}`. -/
theorem mul_mem_rootSpace {γ δ : J → ℤ} {x y : DrinfeldJimbo 𝕜 M N L}
    (hx : x ∈ rootSpace 𝕜 M N L γ) (hy : y ∈ rootSpace 𝕜 M N L δ) :
    x * y ∈ rootSpace 𝕜 M N L (γ + δ) := by
  simp only [Submodule.mem_iInf, rootSpace, LinearMap.comp_apply, LinearMap.mem_eqLocus,
    LinearMap.id_apply, LinearMap.smul_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply] at hx hy ⊢
  intro wt
  have hdrop (z : DrinfeldJimbo 𝕜 M N L) :
      (K (-wt) : DrinfeldJimbo 𝕜 M N L) * (K wt * z) = z := by
    rw [← mul_assoc, K_mul_K, neg_add_cancel, K_zero', one_mul]
  have hsplit : (K wt : DrinfeldJimbo 𝕜 M N L) * (x * y * K (-wt)) =
      (K wt * (x * K (-wt))) * (K wt * (y * K (-wt))) := by
    simp only [mul_assoc]
    rw [hdrop]
  refine hsplit.trans ?_
  rw [hx wt, hy wt, smul_mul_smul_comm, dotProduct_add, zpow_add, Units.val_mul]

end DrinfeldJimbo

end QuantumGroup

section NilHecke

/-- Dots for the model of `NH₂` by 2 × 2 integer matrices: `x₁ = E₂₁` and `x₂ = -E₂₁`. -/
def nhDot :
    Fin 2 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![0, 0; 1, 0], !![0, 0; -1, 0]]

/-- The single crossing of the same 2 × 2 model of `NH₂`, namely `τ = E₁₂`. -/
def nhCross :
    Fin 1 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![0, 1; 0, 0]]

/-- An explicit example: the matrices `x₁ = E₂₁`, `x₂ = -E₂₁` and `τ = E₁₂` obey the nilHecke
relations in the sign convention of Khovanov–Lauda, `τ x₁ - x₂ τ = 1 = x₁ τ - τ x₂`. -/
theorem isNilHeckeFamily_matrix :
    IsNilHeckeFamily nhDot nhCross where
  dot_comm p q := by
    fin_cases p <;> fin_cases q <;> ext row col <;> fin_cases row <;> fin_cases col <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, nhDot]
  sq s := by
    fin_cases s
    ext row col
    fin_cases row <;> fin_cases col <;> simp [Matrix.mul_apply, Fin.sum_univ_two, nhCross]
  braid s t hst := by
    have ht := t.2
    omega
  far s t hst := by
    have ht := t.2
    omega
  dot_far s p hp hp' := by
    fin_cases s
    fin_cases p <;> simp_all
  slide_left s := by
    fin_cases s
    ext row col
    fin_cases row <;> fin_cases col <;> simp [nhDot, nhCross]
  slide_right s := by
    fin_cases s
    ext row col
    fin_cases row <;> fin_cases col <;> simp [nhDot, nhCross]

/-- A non-example: in a nonzero ring the dot slide relation fails when all dots and crossings
are zero. -/
theorem not_isNilHeckeFamily_zero :
    ¬ IsNilHeckeFamily (0 : Fin 2 → ℤ) (0 : Fin 1 → ℤ) := by
  intro bad
  have hslide := bad.slide_left 0
  simp at hslide

section Polynomial

open Equiv

variable (S : Type*) [CommRing S]
variable [IsDomain S] {n : ℕ}

/-- In the polynomial representation on `S[X₀, …, Xₙ]`, the dot `x_p` multiplies by `X_p`. -/
def nhPolyDot (p : Fin (n + 1)) :
    Module.End S (MvPolynomial (Fin (n + 1)) S) :=
  LinearMap.mulLeft S (X p)

/-- The nilCoxeter generator `Tₛ` acts on polynomials as the divided difference `∂ₛ`. -/
private lemma nilCoxeterAction_T (s : Fin n) :
    nilCoxeterAction S (NilCoxeterAlgebra.T S s) = divDiff S s := by
  rw [NilCoxeterAlgebra.T, nilCoxeterAction,
    RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Lauda's `∂ᵢ` is characterised by the equation `(Xᵢ - X_{i+1}) ∂ᵢ g = g - sᵢ g`. -/
private lemma divDiff_spec (s : Fin n) (g : MvPolynomial (Fin (n + 1)) S) :
    (X s.castSucc - X s.succ) * divDiff S s g = g - rename (Perm.coxeterGen n s) g := by
  -- first the variables
  have hgen (p : Fin (n + 1)) : ∃ c, (X s.succ - X s.castSucc) * c =
      (X p - X (Perm.coxeterGen n s p) : MvPolynomial (Fin (n + 1)) S) := by
    rcases eq_or_ne p s.castSucc with rfl | hp
    · refine ⟨-1, ?_⟩
      rw [Perm.coxeterGen, swap_apply_left]
      ring
    rcases eq_or_ne p s.succ with rfl | hp'
    · refine ⟨1, ?_⟩
      rw [Perm.coxeterGen, swap_apply_right]
      ring
    · refine ⟨0, ?_⟩
      rw [Perm.coxeterGen, swap_apply_of_ne_of_ne hp hp']
      ring
  -- then all polynomials, by induction
  have hall (f : MvPolynomial (Fin (n + 1)) S) :
      ∃ q, (X s.succ - X s.castSucc) * q = f - rename (Perm.coxeterGen n s) f := by
    induction f using MvPolynomial.induction_on with
    | C r => exact ⟨0, by rw [rename_C, sub_self, mul_zero]⟩
    | add f₁ f₂ ih₁ ih₂ =>
      obtain ⟨q₁, hq₁⟩ := ih₁
      obtain ⟨q₂, hq₂⟩ := ih₂
      refine ⟨q₁ + q₂, ?_⟩
      rw [map_add]
      linear_combination hq₁ + hq₂
    | mul_X f₁ p ih =>
      obtain ⟨q₁, hq₁⟩ := ih
      obtain ⟨c, hc⟩ := hgen p
      refine ⟨q₁ * X p + rename (Perm.coxeterGen n s) f₁ * c, ?_⟩
      rw [map_mul, rename_X]
      linear_combination X p * hq₁ + rename (Perm.coxeterGen n s) f₁ * hc
  have hdemazure : (X s.succ - X s.castSucc) * demazure S s g =
      g - rename (Perm.coxeterGen n s) g :=
    Classical.epsilon_spec (hall g)
  rw [divDiff, LinearMap.neg_apply]
  linear_combination hdemazure

/-- Uniqueness: a polynomial `q` with `(Xᵢ - X_{i+1}) q = g - sᵢ g` must equal `∂ᵢ g`. -/
private lemma divDiff_eq_of_mul (s : Fin n) (g q : MvPolynomial (Fin (n + 1)) S)
    (hq : (X s.castSucc - X s.succ) * q = g - rename (Perm.coxeterGen n s) g) :
    divDiff S s g = q := by
  have hnz : (X s.castSucc - X s.succ : MvPolynomial (Fin (n + 1)) S) ≠ 0 :=
    sub_ne_zero.mpr (X_injective.ne (Fin.castSucc_lt_succ (i := s)).ne)
  exact mul_left_cancel₀ hnz ((divDiff_spec S s g).trans hq.symm)

/-- The polynomial representation of `NH_{m+1}` due to Lauda: on `S[X₀, …, Xₘ]`, the operators of
multiplication by `Xₐ` together with the divided differences `∂ᵢ` satisfy the nilHecke relations,
signed as in Khovanov–Lauda: `∂ᵢ Xᵢ - X_{i+1} ∂ᵢ = 1 = Xᵢ ∂ᵢ - ∂ᵢ X_{i+1}`. -/
theorem isNilHeckeFamily_polynomial (m : ℕ) :
    IsNilHeckeFamily (nhPolyDot S (n := m)) (divDiff S) where
  dot_comm p q := LinearMap.ext fun g => by
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, nhPolyDot]
    ring
  sq s := by
    rw [← nilCoxeterAction_T, ← map_mul,
      NilCoxeterAlgebra.T, ← map_mul, RingQuot.mkAlgHom_rel S (NilCoxeterAlgebra.Rel.sq s),
      map_zero, map_zero]
  braid s t hst := by
    simp only [NilCoxeterAlgebra.T, ← nilCoxeterAction_T, ← map_mul]
    rw [RingQuot.mkAlgHom_rel S (NilCoxeterAlgebra.Rel.braid s t hst)]
  far s t hst := by
    simp only [NilCoxeterAlgebra.T, ← nilCoxeterAction_T, ← map_mul]
    rw [RingQuot.mkAlgHom_rel S (NilCoxeterAlgebra.Rel.comm s t hst)]
  dot_far s p hp hp' := LinearMap.ext fun g => by
    have hperm : Perm.coxeterGen m s p = p := by
      rw [Perm.coxeterGen, swap_apply_of_ne_of_ne hp hp']
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, nhPolyDot]
    apply divDiff_eq_of_mul S s
    rw [map_mul, rename_X, hperm]
    linear_combination X p * divDiff_spec S s g
  slide_left s := LinearMap.ext fun g => by
    have hperm : Perm.coxeterGen m s s.castSucc = s.succ := by
      rw [Perm.coxeterGen, swap_apply_left]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
      LinearMap.mulLeft_apply, nhPolyDot]
    rw [sub_eq_iff_eq_add]
    apply divDiff_eq_of_mul S s
    rw [map_mul, rename_X, hperm]
    linear_combination X s.succ * divDiff_spec S s g
  slide_right s := LinearMap.ext fun g => by
    have hperm : Perm.coxeterGen m s s.succ = s.castSucc := by
      rw [Perm.coxeterGen, swap_apply_right]
    have hleibniz : divDiff S s (X s.succ * g) = X s.castSucc * divDiff S s g - g := by
      apply divDiff_eq_of_mul S s
      rw [map_mul, rename_X, hperm]
      linear_combination X s.castSucc * divDiff_spec S s g
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
      LinearMap.mulLeft_apply, nhPolyDot]
    rw [hleibniz, sub_sub_cancel]

end Polynomial

/-- Comparison with the presentation of `NH_{m+1}` already in the library: in
`NilHeckeAlgebra S m = RingQuot (NilHeckeAlgebra.Rel S m)` the generators `xₐ` and `uᵢ` are a
nilHecke family. Each constructor of `NilHeckeAlgebra.Rel` supplies one field of
`IsNilHeckeFamily`. -/
theorem isNilHeckeFamily_nilHeckeAlgebra (S : Type*) [CommRing S] (m : ℕ) :
    IsNilHeckeFamily (NilHeckeAlgebra.x S (n := m)) (NilHeckeAlgebra.u S) where
  dot_comm p q := by
    have eqn := RingQuot.mkAlgHom_rel S (NilHeckeAlgebra.Rel.x_comm (R := S) (n := m) p q)
    simp only [map_mul] at eqn
    exact eqn
  sq s := by
    have eqn := RingQuot.mkAlgHom_rel S (NilHeckeAlgebra.Rel.u_sq (R := S) s)
    simp only [map_mul, map_zero] at eqn
    exact eqn
  braid s t hst := by
    have eqn := RingQuot.mkAlgHom_rel S (NilHeckeAlgebra.Rel.u_braid (R := S) s t hst)
    simp only [map_mul] at eqn
    exact eqn
  far s t hst := by
    have eqn := RingQuot.mkAlgHom_rel S (NilHeckeAlgebra.Rel.u_comm (R := S) s t hst)
    simp only [map_mul] at eqn
    exact eqn
  dot_far s p hp hp' := by
    have eqn := RingQuot.mkAlgHom_rel S (NilHeckeAlgebra.Rel.u_x_comm (R := S) s p hp hp')
    simp only [map_mul] at eqn
    exact eqn
  slide_left s := by
    have eqn := RingQuot.mkAlgHom_rel S (NilHeckeAlgebra.Rel.u_x (R := S) (n := m) s)
    simp only [map_mul, map_add, map_one] at eqn
    exact sub_eq_of_eq_add' eqn
  slide_right s := by
    have eqn := RingQuot.mkAlgHom_rel S (NilHeckeAlgebra.Rel.x_u (R := S) (n := m) s)
    simp only [map_mul, map_add, map_one] at eqn
    exact sub_eq_of_eq_add' eqn

/-- The polynomial representation of `NH₃` on `ℤ[x₁, x₂, x₃]` (Lauda, *A categorification of
quantum sl(2)*, §3.2): the dots are multiplication by the `xₐ`, and `τ₁, τ₂` are the divided
differences `∂ᵢ f = (f - sᵢ f)/(xᵢ - x_{i+1})`. With three strands the braid relation has genuine
content. -/
theorem isNilHeckeFamily_polynomial_three : IsNilHeckeFamily
    (nhPolyDot ℤ (n := 2)) (divDiff ℤ) :=
  isNilHeckeFamily_polynomial ℤ 2

end NilHecke

namespace QuiverHecke

/-- The element `true + false` of `ℕ[Bool]`, used as a test weight. -/
abbrev νTF :
    Bool →₀ ℕ :=
  Finsupp.single true 1 + Finsupp.single false 1

/-- The weight zero case: the empty sequence is the only member of `Seq(0)`, hence `Poℓ_0 = k`. -/
theorem seq_zero :
    Seq (0 : Bool →₀ ℕ) = {[]} := by
  ext word
  simp [Seq, Multiset.coe_eq_zero]

/-- Both orderings `(true, false)` and `(false, true)` belong to `Seq(true + false)`, whereas
`(true, true)` does not. -/
theorem seq_pair :
    [true, false] ∈ Seq νTF ∧ [false, true] ∈ Seq νTF ∧
      [true, true] ∉ Seq νTF := by
  simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_smul, Seq,
    Set.mem_ofPred_eq]
  decide

/-- Comparison with the library's `Seq(ν)` (KL-III §2.1.4, catalogue
qt-def-positive-sequence-sseq-and-seq-nu): dropping the signs from the members of
`QuantumGroup.SignedSequence.seq ν` yields exactly `Seq ν`. -/
theorem seq_eq_image_signedSequence_seq {J : Type*} (wt : J →₀ ℕ) :
    Seq wt = List.map Prod.snd '' QuantumGroup.SignedSequence.seq wt := by
  ext word
  constructor
  · intro hword
    refine ⟨word.map fun c => ((1 : ℤˣ), c), ⟨fun e he => ?_, ?_⟩, ?_⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 he
      rfl
    · rw [List.map_map]
      exact (List.map_id word).symm ▸ hword
    · rw [List.map_map]
      exact List.map_id word
  · rintro ⟨signed, ⟨-, hsigned⟩, rfl⟩
    exact hsigned

/-- A sequence of weight `ν` has exactly `|ν|` entries. -/
theorem length_of_mem_seq {J : Type*} {wt : J →₀ ℕ} {word : List J} (hword : word ∈ Seq wt) :
    word.length = Finsupp.degree wt := by
  have hsize := congrArg Multiset.card hword
  simpa [Finsupp.card_toMultiset, Finsupp.degree_apply, Finsupp.sum] using hsize

/-- Comparison with the `Seq(ν)` of KL I (`KLR.seq`, catalogue
qt-def-seq-and-bot-d-top-d-of-a-diagram, KL I §2.1): applying `List.ofFn` to the members of
`KLR.seq |ν| ν` gives precisely `Seq ν`. -/
theorem seq_eq_image_klr_seq {J : Type*} (wt : J →₀ ℕ) :
    Seq wt = (fun s : Fin (Finsupp.degree wt) → J => List.ofFn s) ''
      KLR.seq (Finsupp.degree wt) wt := by
  ext word
  constructor
  · intro hword
    have hsize := length_of_mem_seq hword
    have hback : List.ofFn (fun p => word.get (Fin.cast hsize.symm p)) = word :=
      (List.ofFn_congr hsize word.get).symm.trans (List.ofFn_get word)
    refine ⟨fun p => word.get (Fin.cast hsize.symm p), ?_, hback⟩
    change Finset.univ.val.map _ = _
    rw [Fin.univ_val_map, hback]
    exact hword
  · rintro ⟨s, hmem, rfl⟩
    change (List.ofFn s : Multiset J) = _
    rw [← Fin.univ_val_map]
    exact hmem

/-- Comparison with the ring `Poℓ(ν)` of KL I (`KLR.Pol`, catalogue
qt-def-polynomial-subring-po, KL I (2.34)): for integer coefficients there is a ring isomorphism
`PolyRep ℤ ν ≃+* KLR.Pol |ν| ν`, in which `List.ofFn` pairs up the summands. -/
theorem nonempty_polyRep_ringEquiv_klr_pol {J : Type*} (wt : J →₀ ℕ) :
    Nonempty (PolyRep ℤ wt ≃+* KLR.Pol (Finsupp.degree wt) wt) := by
  have himage := (seq_eq_image_klr_seq wt).symm
  let reindex : KLR.seq (Finsupp.degree wt) wt ≃ Seq wt :=
    Equiv.trans (Equiv.Set.image _ _ List.ofFn_injective) (Equiv.setCongr himage)
  exact Nonempty.intro
    ((RingEquiv.piCongrLeft (fun c : Seq wt => MvPolynomial (Fin c.1.length) ℤ) reindex).symm.trans
      (RingEquiv.piCongrRight fun s =>
        (renameEquiv ℤ (finCongr (List.length_ofFn (f := s.1)))).toRingEquiv))

/-- The case `ν = 0` for `PolyRep`: only the empty sequence occurs and it carries no variables,
hence `Poℓ_0 = S`. -/
theorem polyRep_zero_algEquiv {J : Type*} (S : Type*) [CommRing S] :
    Nonempty (PolyRep S (0 : J →₀ ℕ) ≃ₐ[S] S) := by
  have hempty : ([] : List J) ∈ Seq (0 : J →₀ ℕ) := by simp [Seq]
  have honly : ∀ s : Seq (0 : J →₀ ℕ), s = ⟨[], hempty⟩ := by
    rintro ⟨word, hword⟩
    exact Subtype.ext (by simpa [Seq, Multiset.coe_eq_zero] using hword)
  let _ : Unique (Seq (0 : J →₀ ℕ)) := ⟨⟨⟨[], hempty⟩⟩, honly⟩
  exact ⟨(AlgEquiv.ofRingEquiv (f := RingEquiv.piUnique fun c : Seq (0 : J →₀ ℕ) =>
    MvPolynomial (Fin c.1.length) S) (fun _ => rfl)).trans (isEmptyAlgEquiv S (Fin 0))⟩

/-- The repeated sequence `(j, j)`, as an element of `Seq(2 j)`. -/
def seqII {J : Type*} (j : J) :
    Seq (2 • Finsupp.single j 1) :=
  ⟨[j, j], by
    simp [Seq, two_nsmul]
    rfl⟩

open Classical in
/-- Variables are attached to strands and not to colours: the summand `(j, j)` of `Poℓ_{2j}` has
`x₁ ≠ x₂`. -/
theorem polyRep_single_X_ne {J : Type*} (S : Type*) [CommRing S] [Nontrivial S] (j : J) :
    (Pi.single (seqII j) (X ⟨0, Nat.zero_lt_two⟩) : PolyRep S (2 • Finsupp.single j 1)) ≠
      Pi.single (seqII j) (X ⟨1, Nat.one_lt_two⟩) :=
  fun hsame => zero_ne_one (congrArg Fin.val (X_injective (Pi.single_injective (seqII j) hsame)))

/-- `Bool` as a quiver whose only arrow is `true ⟶ false`. -/
@[instance_reducible, local instance]
def boolQuiver : Quiver.{0} Bool :=
  ⟨fun a b => Fin (if a = true ∧ b = false then 1 else 0)⟩

/-- The sequence `(true, false)` of weight `true + false`. -/
def sTF :
    Seq νTF :=
  ⟨[true, false], seq_pair.left⟩

/-- The sequence `(false, true)` of weight `true + false`. -/
def sFT :
    Seq νTF :=
  ⟨[false, true], seq_pair.right.left⟩

private lemma arrowCount_sTF :
    arrowCount sTF.1 = 1 := by
  change ∑ p : Fin 2, ∑ r : Fin 2,
    (if p < r then Nat.card ([true, false].get p ⟶ [true, false].get r) else 0) = 1
  simp [Fin.sum_univ_two]
  change Nat.card (Fin 1) = 1
  exact (Nat.card_eq_fintype_card (α := Fin 1)).trans (Fintype.card_fin 1)

private lemma arrowCount_sFT :
    arrowCount sFT.1 = 0 := by
  change ∑ p : Fin 2, ∑ r : Fin 2,
    (if p < r then Nat.card ([false, true].get p ⟶ [false, true].get r) else 0) = 0
  simp [Fin.sum_univ_two]
  change Nat.card (Fin 0) = 0
  exact (Nat.card_eq_fintype_card (α := Fin 0)).trans (Fintype.card_fin 0)

open Classical in
/-- How the grading is normalised: the unit of the summand `Poℓ_{s₀}` has degree `0`. -/
theorem single_one_mem_polyRepGradedPart {J : Type*} [Quiver.{0} J] (S : Type*) [CommRing S]
    {wt : J →₀ ℕ} (s₀ : Seq wt) :
    Pi.single s₀ 1 ∈ polyRepGradedPart S s₀ 0 := by
  refine Submodule.mem_pi.2 fun t _ => ?_
  by_cases ht : t = s₀
  swap
  · rw [Pi.single_eq_of_ne ht]
    exact zero_mem _
  · subst ht
    simp only [Pi.single_eq_same, mem_weightedHomogeneousSubmodule, sub_self]
    refine isWeightedHomogeneous_one S _

open Classical in
/-- For the arrow `true ⟶ false` and base point `i₀ = (true, false)`, the element
`1_{(false, true)}` sits in degree `-1`. This fits with `τ` having degree `1`: it sends
`1_{(true,false)}` to `(x₁ + x₂) 1_{(false,true)}`, whose polynomial factor has degree `2`. -/
theorem single_one_sFT_mem :
    Pi.single sFT 1 ∈ polyRepGradedPart ℚ sTF (-1) := by
  have hshift : (-1 : ℤ) - ((arrowCount sFT.1 : ℤ) - arrowCount sTF.1) = 0 := by
    have hnone := arrowCount_sFT
    have hsingle := arrowCount_sTF
    omega
  refine Submodule.mem_pi.2 fun t _ => ?_
  by_cases ht : t = sFT
  swap
  · rw [Pi.single_eq_of_ne ht]
    exact zero_mem _
  · subst ht
    simp only [Pi.single_eq_same, mem_weightedHomogeneousSubmodule, hshift]
    refine isWeightedHomogeneous_one ℚ _

open Classical in
/-- Dots are of degree `2`: the element `x₁ 1_{i₀}` belongs to the degree `2` part. -/
theorem single_X_sTF_mem :
    Pi.single sTF (X ⟨0, by decide⟩) ∈ polyRepGradedPart ℚ sTF 2 := by
  refine Submodule.mem_pi.2 fun t _ => ?_
  by_cases ht : t = sTF
  swap
  · rw [Pi.single_eq_of_ne ht]
    exact zero_mem _
  · subst ht
    simp only [Pi.single_eq_same, mem_weightedHomogeneousSubmodule, sub_self, sub_zero]
    refine isWeightedHomogeneous_X ℚ _ _

end QuiverHecke

namespace AffineHecke

/-- Helper for the tests: recovers the ambient ring of a non-unital subring. -/
abbrev AmbientOf {A : Type*} [NonUnitalNonAssocRing A]
    (_T : NonUnitalSubring A) : Type _ :=
  A

/-- Helper for the tests: given a non-unital subring of a product ring, recovers the factor of
that product at the index `j`. -/
abbrev FactorOf {J : Type*} {A : J → Type*} [∀ j, NonUnitalNonAssocRing (A j)]
    (_T : NonUnitalSubring (∀ j, A j)) (j : J) : Type _ :=
  A j

private lemma single_mem_locSum {k : Type*} [Field k] {m : ℕ} {J : Type*} [DecidableEq J]
    {T : J → Set (MvPolynomial (Fin m) k)} (j : J)
    (z : Localization (Submonoid.closure (T j))) :
    Pi.single j z ∈ QuiverHecke.locSum k m T := by
  refine NonUnitalSubring.subset_closure (Set.mem_iUnion.2 ⟨j, z, ?_⟩)
  convert rfl

private lemma nontrivial_of_locSum {k : Type*} [Field k] {m : ℕ} {J : Type*}
    (T : J → Set (MvPolynomial (Fin m) k)) (hT : ∀ j, ∀ p ∈ T j, p ≠ 0) (j : J) :
    Nontrivial (Localization (Submonoid.closure (T j))) := by
  have hregular : Submonoid.closure (T j) ≤ nonZeroDivisors (MvPolynomial (Fin m) k) :=
    Submonoid.closure_le.2 fun p hp => mem_nonZeroDivisors_of_ne_zero (hT j p hp)
  exact (IsLocalization.injective (M := Submonoid.closure (T j))
    (Localization (Submonoid.closure (T j))) hregular).nontrivial

/-- Since `0` is never among the inverted elements, no summand of `O'` is the zero ring. -/
private lemma nontrivial_factor
    {F : Type*} [Field F] {m : ℕ} {I : Set Fˣ} (c : {c : Fˣ // c ≠ 1}) (κ : Fin m → I) :
    Nontrivial (FactorOf (QuiverHecke.qLocalizedRing F m c I) κ) := by
  refine nontrivial_of_locSum (fun ρ : Fin m → I => {p : MvPolynomial (Fin m) F |
    (∃ s, p = X s) ∨ ∃ s t, s ≠ t ∧
      ((ρ s ≠ ρ t ∧ p = X s - X t) ∨ (c.1 * ρ s ≠ ρ t ∧ p = C (c.1 : F) * X s - X t))})
    (fun ρ p hp hvanish => ?_) κ
  rcases hp with ⟨s, rfl⟩ | ⟨s, t, hst, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · exact X_ne_zero s hvanish
  -- in both remaining cases, evaluate at the `t`-th coordinate vector
  all_goals
    simpa [Pi.single_eq_of_ne hst] using congrArg (eval (Pi.single t (1 : F))) hvanish

open Classical in
/-- Each idempotent `1_κ` is an element of `O' = QuiverHecke.qLocalizedRing k m c Z`. -/
theorem single_one_mem_qLocalizedRing (k : Type*) [Field k] (m : ℕ) (Z : Set kˣ)
    (c : {c : kˣ // c ≠ 1}) (κ : Fin m → Z) :
    (Pi.single κ 1 : AmbientOf (QuiverHecke.qLocalizedRing k m c Z)) ∈
      QuiverHecke.qLocalizedRing k m c Z :=
  single_mem_locSum κ 1

/-- When `Z` is infinite, `O'` does not contain `1`: its elements have finite support, whereas
`1` is nonzero in every one of the (nonzero) summands. -/
theorem one_not_mem_qLocalizedRing (k : Type*) [Field k] (m : ℕ) (Z : Set kˣ) [Infinite Z]
    (c : {c : kˣ // c ≠ 1}) :
    1 ∉ QuiverHecke.qLocalizedRing k (m + 1) c Z := by
  classical
  have finite_support :
      ∀ w ∈ QuiverHecke.qLocalizedRing k (m + 1) c Z, {κ | w κ ≠ 0}.Finite := by
    intro w hw
    unfold QuiverHecke.qLocalizedRing QuiverHecke.locSum at hw
    induction hw using NonUnitalSubring.closure_induction with
    | zero => simp
    | neg w _ ihw => simpa using ihw
    | mul w v _ _ ihw _ => exact ihw.subset fun ρ hρ => left_ne_zero_of_mul hρ
    | add w v _ _ ihw ihv =>
      refine (ihw.union ihv).subset fun ρ hρ => ?_
      by_contra hout
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hout
      exact hρ (by simp [hout.1, hout.2])
    | mem w hw =>
      obtain ⟨κ, z, rfl⟩ := Set.mem_iUnion.1 hw
      refine (Set.finite_singleton κ).subset fun ρ hρ => ?_
      by_contra hne
      have hvanish := Pi.single_eq_of_ne
        (M := FactorOf (QuiverHecke.qLocalizedRing k (m + 1) c Z)) (show ρ ≠ κ from hne) z
      exact hρ (by convert hvanish)
  intro hunit
  have hfin := finite_support 1 hunit
  refine Set.infinite_univ (α := Fin (m + 1) → Z) (hfin.subset fun ρ _ => ?_)
  have := nontrivial_factor (F := k) (I := Z) c ρ
  exact one_ne_zero

open Classical in
/-- The algebra does not collapse when `n = 1`, where there are no `T_i` and hence no content in
the `T`-relations: the image of `1_κ` in the unital hull of `O'H_1` is nonzero. To see this, extend
the inclusion `O' ⊆ ∏_κ` to an algebra map `Hull → ∏_κ`. -/
theorem of_single_one_ne_zero (k : Type*) [Field k] (Z : Set kˣ) (c : {c : kˣ // c ≠ 1})
    (κ : Fin 1 → Z) :
    Localized.of k 1 Z c ⟨_, single_one_mem_qLocalizedRing k 1 Z c κ⟩ ≠ 0 := by
  let φ : FreeAlgebra k (QuiverHecke.qLocalizedRing k 1 c Z ⊕ Fin (1 - 1)) →ₐ[k]
      AmbientOf (QuiverHecke.qLocalizedRing k 1 c Z) :=
    FreeAlgebra.lift k (Sum.elim (fun w => w.1) fun r => absurd r.2 (by omega))
  have hφ : ∀ ⦃u v⦄, Localized.Rel k 1 Z c u v → φ u = φ v := by
    intro u v huv
    cases huv with
    | add w z => simp [φ]
    | mul w z => simp [φ]
    | smul a w z hwz => simp [φ, hwz]
    | quad r => exact absurd r.2 (by omega)
    | far r => exact absurd r.2 (by omega)
    | braid r => exact absurd r.2 (by omega)
    | mixed r => exact absurd r.2 (by omega)
  intro hvanish
  have himg := congrArg (RingQuot.liftAlgHom k ⟨φ, hφ⟩) hvanish
  change RingQuot.liftAlgHom k ⟨φ, hφ⟩ (RingQuot.mkAlgHom k _ (ι k (Sum.inl _))) = _ at himg
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, map_zero] at himg
  have hκ := congrFun himg κ
  simp only [φ, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Pi.single_eq_same, Pi.zero_apply] at hκ
  have := nontrivial_factor (F := k) (I := Z) c κ
  exact one_ne_zero hκ

open Classical in
/-- The action of `s_r` permutes the idempotents, `s_r(1_κ) = 1_{s_r κ}`. Consequently the mixed
relation at `f = 1_κ` reads `T_r 1_κ - 1_{s_rκ} T_r = …`, as in the source. -/
theorem swapAct_single_one (k : Type*) [Field k] (m : ℕ) (Z : Set kˣ) (c : {c : kˣ // c ≠ 1})
    (r : Fin (m - 1)) (κ : Fin m → Z) :
    swapAct k m Z c r (Pi.single κ 1) = Pi.single (κ ∘ QuiverHecke.sw r) 1 := by
  have htwice : ∀ p, QuiverHecke.sw r (QuiverHecke.sw r p) = p := by
    intro p
    simp [QuiverHecke.sw]
  funext ρ
  have hflip : ρ ∘ QuiverHecke.sw r = κ ↔ ρ = κ ∘ QuiverHecke.sw r := by
    constructor <;> rintro rfl <;> funext p <;> simp [htwice]
  simp only [swapAct, RingHom.comp_apply, Pi.evalRingHom_apply, RingHom.pi_apply]
  by_cases hρ : ρ = κ ∘ QuiverHecke.sw r
  swap
  · rw [Pi.single_eq_of_ne (mt hflip.1 hρ), map_zero, Pi.single_eq_of_ne hρ]
  · obtain rfl := hflip.2 hρ
    rw [Pi.single_eq_same, map_one, ← hρ, Pi.single_eq_same]

open Classical in
/-- The defining mixed relation of `O'H_m`, taken at `f = 1_κ` where `κ_r ≠ κ_{r+1}`:
`T_r 1_κ - 1_{s_rκ} T_r = (1 - c) X_{r+1} (X_r - X_{r+1})⁻¹ (1_κ - 1_{s_rκ})`.
Here `w` is the right-hand side, characterised by what it becomes on clearing the denominator. -/
theorem mixed_rel_single_one
    (k : Type*) [Field k] (m : ℕ) (Z : Set kˣ) (c : {c : kˣ // c ≠ 1})
    (r : Fin (m - 1)) (κ : Fin m → Z)
    (hκ : κ (QuiverHecke.lft r) ≠ κ (QuiverHecke.rgt r)) :
    ∃ w : QuiverHecke.qLocalizedRing k m c Z,
      algebraMap (MvPolynomial (Fin m) k)
          (AmbientOf (QuiverHecke.qLocalizedRing k m c Z))
          (X (QuiverHecke.lft r) - X (QuiverHecke.rgt r)) * w.1 =
        algebraMap (MvPolynomial (Fin m) k)
          (AmbientOf (QuiverHecke.qLocalizedRing k m c Z))
          (C (1 - (c.1 : k)) * X (QuiverHecke.rgt r)) *
            (Pi.single κ 1 - Pi.single (κ ∘ QuiverHecke.sw r) 1) ∧
      Localized.T k m Z c r *
            Localized.of k m Z c ⟨_, single_one_mem_qLocalizedRing k m Z c κ⟩ -
          Localized.of k m Z c
              ⟨_, single_one_mem_qLocalizedRing k m Z c (κ ∘ QuiverHecke.sw r)⟩ *
            Localized.T k m Z c r =
        Localized.of k m Z c w := by
  set a := QuiverHecke.lft r
  set b := QuiverHecke.rgt r
  set ρ := κ ∘ QuiverHecke.sw r
  have hends : ρ a = κ b ∧ ρ b = κ a := by
    constructor <;> simp [ρ, a, b, QuiverHecke.sw]
  have hab : a ≠ b := fun heq => hκ (congrArg κ heq)
  have hρ : ρ a ≠ ρ b := fun heq => hκ (hends.2.symm.trans (heq.symm.trans hends.1))
  have hκρ : κ ≠ ρ := fun heq => hκ ((congrFun heq a).trans hends.1)
  -- The quotient `(1 - c) X_b / (X_a - X_b)` exists in each summand whose labels at `a` and `b`
  -- are distinct.
  have hquot : ∀ ξ : Fin m → Z, ξ a ≠ ξ b →
      ∃ y : FactorOf (QuiverHecke.qLocalizedRing k m c Z) ξ,
        algebraMap (MvPolynomial (Fin m) k) _ (X a - X b) * y =
          algebraMap (MvPolynomial (Fin m) k) _ (C (1 - (c.1 : k)) * X b) := by
    intro ξ hξ
    have hden : X a - X b ∈ {p : MvPolynomial (Fin m) k |
        (∃ s, p = X s) ∨ ∃ s t, s ≠ t ∧
          ((ξ s ≠ ξ t ∧ p = X s - X t) ∨
            (c.1 * ξ s ≠ ξ t ∧ p = C (c.1 : k) * X s - X t))} :=
      Or.inr ⟨a, b, hab, Or.inl ⟨hξ, rfl⟩⟩
    refine ⟨_, IsLocalization.mk'_spec'
      (S := FactorOf (QuiverHecke.qLocalizedRing k m c Z) ξ) (C (1 - (c.1 : k)) * X b)
      (⟨X a - X b, Submonoid.subset_closure hden⟩ : Submonoid.closure _)⟩
  choose y hy using hquot
  -- The difference of the quotients at `κ` and at `ρ` is the element we want.
  obtain ⟨w, hw, hclear⟩ : ∃ w : AmbientOf (QuiverHecke.qLocalizedRing k m c Z),
      w ∈ QuiverHecke.qLocalizedRing k m c Z ∧
      algebraMap (MvPolynomial (Fin m) k)
          (AmbientOf (QuiverHecke.qLocalizedRing k m c Z)) (X a - X b) * w =
        algebraMap (MvPolynomial (Fin m) k)
          (AmbientOf (QuiverHecke.qLocalizedRing k m c Z)) (C (1 - (c.1 : k)) * X b) *
            (Pi.single κ 1 - Pi.single ρ 1) := by
    refine ⟨(Pi.single κ (y κ hκ) - Pi.single ρ (y ρ hρ) :
      AmbientOf (QuiverHecke.qLocalizedRing k m c Z)),
      sub_mem (single_mem_locSum _ _) (single_mem_locSum _ _), ?_⟩
    funext ξ
    simp only [Pi.algebraMap_apply, Pi.sub_apply, Pi.mul_apply]
    by_cases hξκ : ξ = κ
    · subst hξκ
      simp only [hy, Pi.single_eq_same, Pi.single_eq_of_ne hκρ, mul_one, sub_zero]
    by_cases hξρ : ξ = ρ
    · subst hξρ
      simp only [hy, Pi.single_eq_same, Pi.single_eq_of_ne hξκ, mul_one, mul_neg, zero_sub]
    simp only [mul_zero, sub_zero, Pi.single_eq_of_ne hξρ, Pi.single_eq_of_ne hξκ]
  -- In `Localized.Rel.mixed` the numerator and the denominator both carry the other sign.
  have hflip :
      algebraMap (MvPolynomial (Fin m) k)
          (AmbientOf (QuiverHecke.qLocalizedRing k m c Z)) (X b - X a) * w =
        algebraMap (MvPolynomial (Fin m) k)
          (AmbientOf (QuiverHecke.qLocalizedRing k m c Z)) (C ((c.1 : k) - 1) * X b) *
            (Pi.single κ 1 - Pi.single ρ 1) := by
    have hden : (X b - X a : MvPolynomial (Fin m) k) = -(X a - X b) := (neg_sub _ _).symm
    have hnum : (c.1 : k) - 1 = -(1 - (c.1 : k)) := (neg_sub _ _).symm
    rw [hden, hnum]
    simp only [map_neg, neg_mul, hclear]
  have hperm :
      ((⟨_, single_one_mem_qLocalizedRing k m Z c ρ⟩ : QuiverHecke.qLocalizedRing k m c Z) :
        AmbientOf (QuiverHecke.qLocalizedRing k m c Z)) =
      swapAct k m Z c r
        (⟨_, single_one_mem_qLocalizedRing k m Z c κ⟩ : QuiverHecke.qLocalizedRing k m c Z) :=
    (swapAct_single_one k m Z c r κ).symm
  have hmixed := RingQuot.mkAlgHom_rel k (Localized.Rel.mixed r _ _ ⟨w, hw⟩ hperm hflip)
  rw [map_sub, map_mul, map_mul] at hmixed
  exact ⟨⟨w, hw⟩, hclear, hmixed⟩

end AffineHecke

namespace CategoryTheory.Linear

open TensorProduct

variable (R : Type*) [CommRing R] (T : Type*) [Ring T] [Algebra R T]
variable {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear R 𝒟]

/-- Sending `s` to `1 ⊗ s` is a multiplicative map from `T` to the endomorphisms of an object of
`T ⊗_R 𝒟`: `(1 ⊗ s)(1 ⊗ t) = 1 ⊗ st`. Since `T` need not be commutative, this is sensitive to the
order of composition. -/
theorem baseChange_end_mul (Q : BaseChange R T 𝒟) (s t : T) :
    (show End Q from 𝟙 Q.as ⊗ₜ[R] s) *
        (show End Q from 𝟙 Q.as ⊗ₜ[R] t) =
      show End Q from 𝟙 Q.as ⊗ₜ[R] (s * t) := by
  rw [End.mul_def]
  change BaseChange.comp R T Q.as Q.as Q.as (𝟙 Q.as ⊗ₜ[R] t) (𝟙 Q.as ⊗ₜ[R] s) =
    𝟙 Q.as ⊗ₜ[R] (s * t)
  simp [BaseChange.comp]

/-- Composition is preserved by `u ↦ u ⊗ 1`, going from `𝒟` to `T ⊗_R 𝒟`. -/
theorem baseChange_comp_tmul_one {P Q W : BaseChange R T 𝒟}
    (u : P.as ⟶ Q.as) (v : Q.as ⟶ W.as) :
    (show P ⟶ Q from u ⊗ₜ[R] (1 : T)) ≫
        (show Q ⟶ W from v ⊗ₜ[R] (1 : T)) =
      show P ⟶ W from (u ≫ v) ⊗ₜ[R] (1 : T) := by
  change BaseChange.comp R T P.as Q.as W.as (u ⊗ₜ[R] (1 : T)) (v ⊗ₜ[R] (1 : T)) =
    (u ≫ v) ⊗ₜ[R] (1 : T)
  simp [BaseChange.comp]

/-- Nothing happens to the Hom spaces when the base is changed from `R` to itself: the map
`u ↦ u ⊗ 1` is inverse to `TensorProduct.rid`, hence bijective. -/
theorem baseChange_self_bijective (P Q : BaseChange R R 𝒟) :
    Function.Bijective
      (fun u : P.as ⟶ Q.as => (show P ⟶ Q from u ⊗ₜ[R] (1 : R))) := by
  have hinv : (fun u : P.as ⟶ Q.as => (show P ⟶ Q from u ⊗ₜ[R] (1 : R))) =
      (TensorProduct.rid R (P.as ⟶ Q.as)).symm := by
    funext u
    exact (TensorProduct.rid_symm_apply u).symm
  rw [hinv]
  refine (TensorProduct.rid R (P.as ⟶ Q.as)).symm.bijective

/-- `ℤ` as an object of `ℚ ⊗_ℤ Ab`. This is the construction in §2.2.1 of Rouquier,
*2-Kac–Moody algebras*, with base `ℤ`, algebra `ℚ` and category `ModuleCat ℤ`, the latter being
`ℤ`-linear through `ℤ → Z(Ab)`. -/
def baseChangeIntRat :
    BaseChange ℤ ℚ (ModuleCat.{0} ℤ) := ⟨ModuleCat.of ℤ ℤ⟩

/-- `ℚ ⊗_ℤ Ab` is not the zero category: `ℤ` has a nonzero identity in
`End(ℤ) = End_ℤ(ℤ) ⊗_ℤ ℚ`, as `u ⊗ a ↦ u(1) a` takes `𝟙 = 𝟙 ⊗ 1` to `1`. -/
theorem baseChangeIntRat_id_ne_zero :
    𝟙 baseChangeIntRat ≠ 0 := by
  intro hvanish
  let atOne : (ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) →ₗ[ℤ] ℚ →ₗ[ℤ] ℚ := {
    toFun u := LinearMap.lsmul ℤ ℚ (u.hom (1 : ℤ))
    map_add' u v := by
      ext
      simp
    map_smul' a u := by
      ext
      simp [mul_smul]
  }
  have hnull : TensorProduct.lift atOne
      (0 : (ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) ⊗[ℤ] ℚ) = 0 := map_zero _
  have himg := congrArg (TensorProduct.lift atOne) hvanish
  have hunit : TensorProduct.lift atOne (𝟙 (ModuleCat.of ℤ ℤ) ⊗ₜ[ℤ] (1 : ℚ)) = 0 :=
    himg.trans hnull
  simp only [atOne, TensorProduct.lift.tmul] at hunit
  simp at hunit

end CategoryTheory.Linear

namespace AffineHecke

open Classical in
/-- Rouquier's `O'` is `QuiverHecke.qLocalizedRing`. Inside the product
`∏_κ k[X_1, …, X_m][X_a⁻¹, (X_a - X_b)⁻¹ (κ_a ≠ κ_b), (c X_a - X_b)⁻¹ (c κ_a ≠ κ_b)]` it consists
of exactly the families with finite support; in other words, it is the direct sum of these rings
over `κ ∈ Zᵐ` (Rouquier, §3.3, pp. 30–31).
Catalogue: qt-def-the-non-unitary-algebra-o. -/
theorem qLocalizedRing_mem_iff_finite_support
    (k : Type*) [Field k] (m : ℕ) (Z : Set kˣ) (c : {c : kˣ // c ≠ 1})
    (z : AmbientOf (QuiverHecke.qLocalizedRing k m c Z)) :
    z ∈ QuiverHecke.qLocalizedRing k m c Z ↔
      {κ | z κ ≠ 0}.Finite := by
  constructor
  · -- The generators have finite support, and the ring operations preserve this.
    intro hz
    unfold QuiverHecke.qLocalizedRing QuiverHecke.locSum at hz
    induction hz using NonUnitalSubring.closure_induction with
    | mem w hw =>
      obtain ⟨κ, y, rfl⟩ := Set.mem_iUnion.1 hw
      refine (Set.finite_singleton κ).subset fun ξ hξ => ?_
      by_contra hne
      have hvanish := Pi.single_eq_of_ne
        (M := FactorOf (QuiverHecke.qLocalizedRing k m c Z)) (show ξ ≠ κ from hne) y
      exact hξ (by convert hvanish)
    | add w v _ _ ihw ihv =>
      refine (ihw.union ihv).subset fun ξ hξ => ?_
      by_contra hout
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hout
      exact hξ (by simp [hout.1, hout.2])
    | mul w v _ _ ihw _ => exact ihw.subset fun ξ hξ => left_ne_zero_of_mul hξ
    | neg w _ ihw => simpa using ihw
    | zero => simp
  · -- In the other direction, add up the finitely many nonzero components.
    intro hsupp
    have hpart : ∀ κ, (Pi.single κ (z κ) : AmbientOf (QuiverHecke.qLocalizedRing k m c Z)) ∈
        QuiverHecke.qLocalizedRing k m c Z := fun κ => single_mem_locSum _ _
    have hsum : z = ∑ κ ∈ hsupp.toFinset, Pi.single κ (z κ) := by
      funext ξ
      rw [Finset.sum_apply,
        Finset.sum_eq_single ξ (fun κ _ hne => Pi.single_eq_of_ne' hne _)
          (fun hout => by
            rw [Pi.single_eq_same]
            simpa using hout),
        Pi.single_eq_same]
    rw [hsum]
    exact sum_mem fun κ _ => hpart κ

end AffineHecke

namespace QuantumGroup

namespace DrinfeldJimbo

variable (𝕜 : Type*) [Field 𝕜]
variable {J : Type*} [Fintype J] [DecidableEq J]
variable (M N L : Matrix J J ℤ)

/-- What characterises the two triangular parts: among subalgebras, `negativePart` is the least
one that contains all the `F_j`, and `positivePart` the least one that contains all the `E_j`. -/
theorem triangularParts_le_iff
    (S : Subalgebra (RatFunc 𝕜) (DrinfeldJimbo 𝕜 M N L)) :
    (negativePart 𝕜 M N L ≤ S ↔ ∀ j, F j ∈ S) ∧
      (positivePart 𝕜 M N L ≤ S ↔ ∀ j, E j ∈ S) := by
  refine ⟨?_, ?_⟩ <;> exact Algebra.adjoin_le_iff.trans Set.range_subset_iff

end DrinfeldJimbo

end QuantumGroup
