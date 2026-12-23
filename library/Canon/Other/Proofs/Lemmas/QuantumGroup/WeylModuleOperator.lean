import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixBraiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylLattice
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PartialTraceCyclic
import Canon.Other.Proofs.QuantumInvariant.ModuleInvariant

/-!
# The enhanced Yang–Baxter operator of a Weyl module

At a transcendental parameter and in finite type the R-matrix and `K_2ρ` make every Weyl module
into an enhanced Yang–Baxter operator. The partial traces of the braiding and of its inverse
commute with every `F i`, so they are scalars; the first is read off on the highest weight vector
and the second on a vector of the weight `w₀ λ`, which every `F i` kills. They are inverse to
each other as the longest element keeps the form and negates `2ρ`.

## Main statements

* `Canon.LusztigSpecialisation.exists_isModuleOperator_weylModule`: existence of the operator,
  with its twist.
-/

noncomputable section

open TensorProduct

namespace Canon

section PartialTrace

variable {k M N : Type*} [CommRing k]
  [AddCommGroup M] [Module k M] [Module.Free k M] [Module.Finite k M]
  [AddCommGroup N] [Module k N] [Module.Free k N] [Module.Finite k N]

/-- If `c` commutes with `F ⊗ 1 + G ⊗ F` and with `G ⊗ G`, and `μ` and `G` move past `F` by the
same scalar, then the partial trace of `c (1 ⊗ μ)` commutes with `F`. -/
lemma commute_partialTraceRight {c : Module.End k (M ⊗[k] M)} {F G G' μ : Module.End k M}
    {t : k} (hS : Commute c (LinearMap.rTensor M F + TensorProduct.map G F))
    (hG : Commute c (TensorProduct.map G G)) (hG' : G' * G = 1)
    (h1 : F * μ = t • (μ * F)) (h2 : G * (μ * F) * G' = t • (μ * F)) :
    Commute (partialTraceRight (c * μ.lTensor M)) F := by
  set Y := partialTraceRight (c * μ.lTensor M) with hY
  set X := partialTraceRight (c * (μ * F).lTensor M) with hX
  have hl : ∀ p q : Module.End k M, p.lTensor M * q.rTensor M = q.rTensor M * p.lTensor M :=
    fun p q => TensorProduct.ext' fun x y => by simp
  have hmap : ∀ p q : Module.End k M, TensorProduct.map p q = p.rTensor M * q.lTensor M :=
    fun p q => TensorProduct.ext' fun x y => by simp
  have hl2 : ∀ p q : Module.End k M, p.lTensor M * q.lTensor M = (p * q).lTensor M :=
    fun p q => (LinearMap.lTensor_comp M p q).symm
  have e1 : partialTraceRight (c * (LinearMap.rTensor M F + TensorProduct.map G F) *
      μ.lTensor M) = Y * F + t • (X * G) := by
    rw [mul_add, add_mul, map_add, hY, hX, hmap, mul_assoc c (LinearMap.rTensor M F), ← hl,
      ← mul_assoc, partialTraceRight_mul_rTensor, mul_assoc c (_ * _), mul_assoc, hl2, h1,
      LinearMap.lTensor_smul, mul_smul_comm, mul_smul_comm, map_smul, ← hl, ← mul_assoc,
      partialTraceRight_mul_rTensor]
  have e2 : partialTraceRight ((LinearMap.rTensor M F + TensorProduct.map G F) * c *
      μ.lTensor M) = F * Y + G * X := by
    rw [add_mul, add_mul, map_add, mul_assoc, partialTraceRight_rTensor_mul, ← hY, hmap,
      mul_assoc, mul_assoc (G.rTensor M), partialTraceRight_rTensor_mul,
      partialTraceRight_lTensor_comm, mul_assoc, hl2, ← hX]
  have e3 : G * X = t • (X * G) := by
    rw [hX, ← partialTraceRight_rTensor_mul,
      show G.rTensor M = G'.lTensor M * TensorProduct.map G G by
        rw [hmap, ← mul_assoc, hl, mul_assoc, hl2, hG', Module.End.one_eq_id,
          LinearMap.lTensor_id, ← Module.End.one_eq_id, mul_one],
      mul_assoc, partialTraceRight_lTensor_comm, ← mul_assoc (TensorProduct.map G G), ← hG.eq,
      hmap, mul_assoc c, mul_assoc (G.rTensor M), hl2, mul_assoc c, mul_assoc (G.rTensor M), hl2,
      ← hl, ← mul_assoc, partialTraceRight_mul_rTensor, h2, LinearMap.lTensor_smul,
      mul_smul_comm, map_smul, smul_mul_assoc]
  have e := hS.eq ▸ e1
  rw [e2, e3] at e
  exact (add_right_cancel e).symm

/-- If `c` commutes with `G ⊗ G` and `μ` with `G`, the partial trace of `c (1 ⊗ μ)` commutes
with `G`. -/
lemma commute_partialTraceRight_of_commute {c : Module.End k (M ⊗[k] M)}
    {G G' μ : Module.End k M} (hG : Commute c (TensorProduct.map G G)) (hG' : G * G' = 1)
    (hμ : Commute G μ) : Commute G (partialTraceRight (c * μ.lTensor M)) := by
  have hmap : TensorProduct.map G G = G.rTensor M * G.lTensor M :=
    TensorProduct.ext' fun x y => by simp
  have hl : μ.lTensor M * G.rTensor M = G.rTensor M * μ.lTensor M :=
    TensorProduct.ext' fun x y => by simp
  have hone : G.lTensor M * G'.lTensor M = 1 := by
    rw [← LinearMap.lTensor_mul, hG', Module.End.one_eq_id, LinearMap.lTensor_id]; rfl
  have hr : G.rTensor M = TensorProduct.map G G * G'.lTensor M := by
    rw [hmap, mul_assoc, hone, mul_one]
  calc G * partialTraceRight (c * μ.lTensor M)
      = partialTraceRight (G'.lTensor M * TensorProduct.map G G * (c * μ.lTensor M)) := by
        rw [← partialTraceRight_rTensor_mul, hmap]
        congr 2
        have hcomm : G.rTensor M * G.lTensor M = G.lTensor M * G.rTensor M :=
          TensorProduct.ext' fun x y => by simp
        have hone' : G'.lTensor M * G.rTensor M = G.rTensor M * G'.lTensor M :=
          TensorProduct.ext' fun x y => by simp
        rw [← mul_assoc, hone', mul_assoc, ← LinearMap.lTensor_mul,
          show G' * G = 1 from mul_eq_one_comm.1 hG', Module.End.one_eq_id,
          LinearMap.lTensor_id, ← Module.End.one_eq_id, mul_one]
    _ = partialTraceRight (c * (TensorProduct.map G G * (μ.lTensor M * G'.lTensor M))) := by
        rw [mul_assoc, partialTraceRight_lTensor_comm]
        simp only [mul_assoc]
        rw [← mul_assoc (TensorProduct.map G G) c, ← hG.eq, mul_assoc]
    _ = partialTraceRight (c * μ.lTensor M) * G := by
        rw [← partialTraceRight_mul_rTensor, hmap, mul_assoc c]
        congr 2
        rw [mul_assoc, ← mul_assoc (G.lTensor M), ← LinearMap.lTensor_mul, hμ.eq,
          LinearMap.lTensor_mul, mul_assoc, hone, mul_one, hl]

end PartialTrace

namespace LusztigSpecialisation

open QuantumGroup (rootVectorF rMatrixMonomialF negImage exists_rootVectorF_eq_smul_negImage)
open NegativeHalf (qVar_pow_ne_one)

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  (hζ : Function.Injective (evalLaurent ζ))
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- Root vectors in the `F i` kill vectors killed by every `F i`. -/
lemma rootVectorF_apply_eq_zero (hD : D.IsFiniteType) {w : List I} (hw : D.IsReducedWord w)
    (r : Fin w.length) {v : V} (hv : ∀ i, genericAction D hζ V (QuantumGroup.F i) v = 0) :
    genericAction D hζ V (rootVectorF D.rootLattice qVar w r) v = 0 := by
  obtain ⟨B⟩ := QuantumGroup.nonempty_wordBasis (k := RatFunc ℚ) (q := qVar) qVar_pow_ne_one hD hw
  obtain ⟨c, -, hc⟩ := exists_rootVectorF_eq_smul_negImage (R := D.rootLattice) (q := qVar)
    qVar_pow_ne_one B hD hw r
  rw [hc, genericAction_smul, LinearMap.smul_apply]
  refine smul_eq_zero_of_right _ ?_
  have hy := B.mem_degree r
  generalize B.vec r = y at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rcases List.eq_nil_or_concat u with rfl | ⟨u, l, rfl⟩
    · exact absurd hu.symm (by simpa using CartanDatum.wordRoot_ne_zero (D := D) w r)
    · simp [map_mul, hv]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, genericAction_smul, LinearMap.smul_apply, ha, smul_zero]

/-- A monomial with a positive exponent kills vectors killed by every `F i`. -/
lemma rMatrixMonomialF_apply_eq_zero (hD : D.IsFiniteType) {w : List I} (hw : D.IsReducedWord w)
    {m : Fin w.length → ℕ} (hm : m ≠ 0) {v : V}
    (hv : ∀ i, genericAction D hζ V (QuantumGroup.F i) v = 0) :
    genericAction D hζ V (rMatrixMonomialF D.rootLattice qVar w m) v = 0 := by
  rw [rMatrixMonomialF, genericAction_prod_ofFn_smul, LinearMap.smul_apply]
  refine smul_eq_zero_of_right _ ?_
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hm
  have key : ∀ t, m t ≠ 0 →
      (genericAction D hζ V (rootVectorF D.rootLattice qVar w t) ^ m t) v = 0 := fun t ht => by
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero ht
    rw [he, pow_succ, Module.End.mul_apply, rootVectorF_apply_eq_zero hζ hD hw t hv, map_zero]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  rcases QuantumGroup.prod_smul_eq_zero (A := Module.End k V) (fun a => map_zero a) (v := v)
      (l := List.ofFn fun t => genericAction D hζ V (rootVectorF D.rootLattice qVar w t) ^ m t)
      (fun a ha => by
        obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ha
        rcases eq_or_ne (m t) 0 with ht | ht
        · exact Or.inl (by simp [ht])
        · exact Or.inr (key t ht)) with ⟨-, h⟩ | h
  · exact absurd ((key r hr).symm.trans (h _ (List.mem_ofFn.2 ⟨r, rfl⟩))) (Ne.symm hv0)
  · exact h

variable [Fintype I] {s : kˣ} {word : List I}

include hζ in
/-- The R-matrix is diagonal where the second vector is killed by every `F i`. -/
lemma IsRMatrixAction.apply_of_lowest (hD : D.IsFiniteType) {R : V ⊗[k] V →ₗ[k] V ⊗[k] V}
    (h : IsRMatrixAction D ζ s word V V R) {μ ν : I → ℤ} {v w : V}
    (hv : v ∈ weightSpace D ζ V μ) (hw : w ∈ weightSpace D ζ V ν)
    (hF : ∀ i, genericAction D hζ V (QuantumGroup.F i) w = 0) :
    R (v ⊗ₜ w) = ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k) • (v ⊗ₜ w) := by
  obtain ⟨-, hword, -, -, hR⟩ := h
  rw [(hR μ ν v hv w hw).2, finsum_eq_single _ 0 fun m hm => ?_]
  · rw [rMatrixTerm, formMonomialE_zero, formMonomialF_zero, map_one, one_smul, one_smul]
    simp [rMatrixCoefficient, monomialWeight, qFactorial_zero]
  · rw [rMatrixTerm, ← genericAction_coe hζ (formMonomialF D word m) w, coe_formMonomialF,
      rMatrixMonomialF_apply_eq_zero hζ hD hword.1 hm hF, tmul_zero, smul_zero]

omit [Fintype I] in
/-- The partial trace of `c (1 ⊗ K_2ρ)` on a weight vector on which `c` is diagonal. -/
lemma partialTraceRight_apply_of_diagonal [FiniteDimensional k V] (hV : IsTypeOne D ζ V)
    {c : Module.End k (V ⊗[k] V)} {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D ζ V μ)
    (f : (I → ℤ) → k) (hc : ∀ ν, ∀ w ∈ weightSpace D ζ V ν, c (v ⊗ₜ w) = f ν • (w ⊗ₜ v)) :
    partialTraceRight
        (c * (genericAction D hζ V (QuantumGroup.K D.twoRho)).lTensor V) v =
      (((ζ ^ D.weightPairing μ D.twoRho : kˣ) : k) * f μ) • v := by
  obtain ⟨ι, _, b, wt, hb⟩ := exists_weightBasis D ζ V hV
  rw [partialTraceRight_apply b]
  have hterm : ∀ j, TensorProduct.rid k V ((b.coord j).lTensor V
      ((c * (genericAction D hζ V (QuantumGroup.K D.twoRho)).lTensor V) (v ⊗ₜ b j))) =
      (((ζ ^ D.weightPairing μ D.twoRho : kˣ) : k) * f μ) • (b.repr v j • b j) := fun j => by
    rw [Module.End.mul_apply, LinearMap.lTensor_tmul, genericAction_K_apply hζ (hb j),
      tmul_smul, map_smul, hc _ _ (hb j)]
    rcases eq_or_ne (b.repr v j) 0 with h0 | h0
    · simp [h0]
    · obtain rfl := eq_of_repr_ne_zero hζ b hb (mem_weightSpace.1 hv).1 h0
      simp [smul_smul, mul_assoc, mul_left_comm]
  simp only [hterm, ← Finset.smul_sum, b.sum_repr]

omit [Fintype I] in
/-- The Weyl module is the smallest subspace with its highest vector that the `F i` keep. -/
lemma weylModule_induction {n : I → ℕ} (S : Submodule k (WeylModule D ζ n))
    (h0 : weylVector D ζ n ∈ S)
    (hF : ∀ i, ∀ v ∈ S, genericAction D hζ _ (QuantumGroup.F i) v ∈ S) : S = ⊤ := by
  rw [eq_top_iff, ← span_fMonomial_smul_weylVector, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => simpa [lusztigForm.fMonomial] using h0
  | cons x l ih =>
    obtain ⟨i, r⟩ := x
    simp only [SetLike.mem_coe] at ih ⊢
    rw [show lusztigForm.fMonomial D ((i, r) :: l) =
        lusztigForm.dividedF D i r * lusztigForm.fMonomial D l from List.prod_cons, map_mul,
      mul_smul, ← genericAction_coe hζ]
    generalize ofForm D ζ (lusztigForm.fMonomial D l) • weylVector D ζ n = v at ih ⊢
    show genericAction D hζ _ (QuantumGroup.dividedF i r) v ∈ S
    rw [QuantumGroup.dividedF, genericAction_smul, LinearMap.smul_apply, map_pow]
    refine S.smul_mem _ ?_
    induction r with
    | zero => simpa using ih
    | succ r ihr => rw [pow_succ', Module.End.mul_apply]; exact hF i _ ihr

omit [Fintype I] in
/-- A Weyl module is generated under the `F i` by singular vectors. -/
lemma isFGenerated_weylModule {n : I → ℕ} : IsFGenerated D hζ (WeylModule D ζ n) :=
  fun S htop hF => weylModule_induction hζ S
    (htop _ _ (weylVector_mem_weightSpace (D := D)) fun i => by
      rw [genericAction_E]
      exact dividedE_smul_weylVector i one_ne_zero) hF

variable {n : I → ℕ}

omit [Fintype I] in
include hζ in
/-- An endomorphism of a Weyl module that commutes with every `F i` and multiplies the highest
vector by a scalar is that scalar. -/
lemma eq_smul_one_of_commute_F {Y : Module.End k (WeylModule D ζ n)} {a : k}
    (hY : ∀ i, Commute Y (genericAction D hζ _ (QuantumGroup.F i)))
    (h0 : Y (weylVector D ζ n) = a • weylVector D ζ n) : Y = a • 1 := by
  have hS := weylModule_induction hζ (LinearMap.eqLocus Y (a • 1)) (by simpa using h0)
    fun i v hv => by
      have e := LinearMap.congr_fun (hY i).eq v
      simp only [LinearMap.mem_eqLocus, Module.End.mul_apply, LinearMap.smul_apply,
        Module.End.one_apply] at hv e ⊢
      rw [e, hv, map_smul]
  exact LinearMap.ext fun v => LinearMap.mem_eqLocus.1 (hS ▸ Submodule.mem_top (x := v))

include hζ in
/-- A Weyl module has a non-zero vector killed by every `F i`, of a weight with the norm of the
highest weight and the opposite value on `2ρ`. -/
lemma exists_lowest_weylVector (hD : D.IsFiniteType) :
    ∃ (μ : I → ℤ) (u : WeylModule D ζ n), u ≠ 0 ∧ u ∈ weightSpace D ζ _ μ ∧
      (∀ i, genericAction D hζ _ (QuantumGroup.F i) u = 0) ∧
      D.weightExponent μ μ = D.weightExponent (fun i => (n i : ℤ)) (fun i => (n i : ℤ)) ∧
      D.weightPairing μ D.twoRho = -D.weightPairing (fun i => (n i : ℤ)) D.twoRho := by
  have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  have hV := isTypeOne_weylModule D ζ n
  set l : I → ℤ := fun i => (n i : ℤ)
  -- reflections carry weights to weights
  have hrefl : ∀ (w : List I) {μ : I → ℤ}, weightSpace D ζ (WeylModule D ζ n) μ ≠ ⊥ →
      weightSpace D ζ (WeylModule D ζ n) (D.weightWord w μ) ≠ ⊥ := fun w _ hμ =>
    weightSpace_weylGroup_ne_bot (D.weightWord_mem_weylGroup w) hμ
  obtain ⟨word, hword⟩ := hD.exists_isLongestWord
  set μ := D.weightWord word.reverse l with hμdef
  have hμl : D.weightWord word μ = l := D.weightWord_reverse_apply word l
  obtain ⟨-, hl0, hmax⟩ := isGreatestWeight_weylModule (ζ := ζ) (n := n) hD
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 (hrefl word.reverse hl0)
  refine ⟨μ, u, hu0, hu, fun i => by_contra fun hne => ?_, ?_, ?_⟩
  · have hmem : genericAction D hζ (WeylModule D ζ n) (QuantumGroup.F i) u ∈
        weightSpace D ζ (WeylModule D ζ n) (μ - D.weightLattice.root i) := by
      rw [sub_eq_add_neg, show D.weightLattice.root i =
        D.weightLattice.rootHom (Finsupp.single i 1) by simp, ← map_neg]
      refine genericAction_mem_weightSpace hζ hV (fun j => ?_) hu
      rw [QuantumGroup.K_mul_F, CartanDatum.weightLattice_rootHom_apply, map_neg, mul_neg]
      simp [D.symmetrizable j i, CartanDatum.rootLattice]
      rfl
    obtain ⟨x, hx, he⟩ := hmax _ (hrefl word ((Submodule.ne_bot_iff _).2 ⟨_, hmem, hne⟩))
    rw [map_sub, hμl, show D.weightLattice.root i =
      D.weightLattice.rootHom (Finsupp.single i 1) by simp, ← D.rootHom_wordProd] at he
    have hx' : x = D.wordProd word (Finsupp.single i 1) :=
      hD.rootHom_injective (by linear_combination (norm := module) -he)
    have h0 := (D.wordProd word).map_ne_zero_iff.2
      (Finsupp.single_ne_zero.2 (one_ne_zero : (1 : ℤ) ≠ 0) : Finsupp.single i (1 : ℤ) ≠ 0)
    exact h0 (le_antisymm (hword.2 i) (hx' ▸ hx))
  · rw [← hD.weightExponent_weightWord word, hμl]
  · rcases isEmpty_or_nonempty I with hI | hI
    · simp [show D.twoRho = 0 from Finsupp.ext fun i => isEmptyElim i]
    have h := hD.gcd_mul_weightExponent_rootHom μ D.twoRho
    rw [← hD.weightExponent_weightWord word, hμl, ← D.rootHom_wordProd,
      hword.wordProd_twoRho hD, hD.gcd_mul_weightExponent_rootHom, map_neg] at h
    exact (mul_left_cancel₀ (Int.natCast_ne_zero.2 D.weightDenominator_pos.ne') h).symm

variable (D) in
/-- The exponent of `s` in the twist of the Weyl module of highest weight `n`. -/
def weylTwistExponent (n : I → ℕ) : ℤ :=
  D.symmetriserGcd * D.weightExponent (fun i => (n i : ℤ)) (fun i => (n i : ℤ)) +
    D.weightDenominator * D.weightPairing (fun i => (n i : ℤ)) D.twoRho

include hζ in
/-- In finite type a Weyl module at a transcendental parameter has an operator for every word of
the longest element, whose twist is `ζ ^ (λ | λ + 2ρ)`. -/
theorem exists_isModuleOperator_weylModule [FiniteDimensional k (WeylModule D ζ n)]
    (hD : D.IsFiniteType) (hs : s ^ D.weightDenominator = ζ) (hword : D.IsLongestWord word) :
    ∃ e : EnhancedYangBaxterOperator k (WeylModule D ζ n),
      IsModuleOperator D ζ s (WeylModule D ζ n) word e ∧
        e.a = s ^ weylTwistExponent D n := by
  set V := WeylModule D ζ n
  have hV := isTypeOne_weylModule D ζ n
  set l : I → ℤ := fun i => (n i : ℤ)
  obtain ⟨R, hR, hbij, -⟩ := exists_isRMatrixAction hζ hD hs hword hV hV
  let cR := (LinearEquiv.ofBijective R hbij).trans (TensorProduct.comm k V V)
  let M : V ≃ₗ[k] V := LinearEquiv.ofBijective
    (genericAction D hζ V (QuantumGroup.K D.twoRho))
    ⟨genericAction_K_injective hζ _, LinearMap.surjective_of_injective
      (genericAction_K_injective hζ _)⟩
  obtain ⟨hcF, hcK⟩ := hR.commute_square hζ hD
  set A := s ^ weylTwistExponent D n with hA
  have hexp : ∀ a : ℤ, ζ ^ a = s ^ ((D.weightDenominator : ℤ) * a) := fun a => by
    rw [zpow_mul, zpow_natCast, hs]
  -- both partial traces commute with the `F i`, hence are scalars
  have hscalar : ∀ (c : Module.End k (V ⊗[k] V)) (a : k),
      (∀ i, Commute c (squareF D hζ V i)) → (∀ γ, Commute c (squareK D hζ V γ)) →
      (∀ Y : Module.End k V, Y = partialTraceRight (c * M.toLinearMap.lTensor V) →
        (∀ i, Commute Y (genericAction D hζ V (QuantumGroup.F i))) → Y = a • 1) →
      partialTraceRight (c * M.toLinearMap.lTensor V) = a • 1 := by
    intro c a hF hK h
    refine h _ rfl fun i => ?_
    have hK' : ∀ γ δ : I →₀ ℤ, genericAction D hζ V (QuantumGroup.K γ) *
        genericAction D hζ V (QuantumGroup.K δ) = genericAction D hζ V (QuantumGroup.K (γ + δ)) :=
      fun γ δ => by rw [← map_mul, QuantumGroup.K_mul_K]
    have hKF : ∀ γ, genericAction D hζ V (QuantumGroup.K γ) *
        genericAction D hζ V (QuantumGroup.F i) =
        ((ζ ^ (-((D.d i : ℤ) * D.rootLattice.coroot i γ)) : kˣ) : k) •
          (genericAction D hζ V (QuantumGroup.F i) *
            genericAction D hζ V (QuantumGroup.K γ)) := fun γ => by
      rw [← map_mul, QuantumGroup.K_mul_F, genericAction_smul, map_mul, map_qVar_zpow]
    refine commute_partialTraceRight (G := genericAction D hζ V
      (QuantumGroup.K (-Finsupp.single i 1))) (t := ((ζ ^ (2 * (D.d i : ℤ)) : kˣ) : k))
      (G' := genericAction D hζ V (QuantumGroup.K (Finsupp.single i 1))) (hF i) (hK _)
      (by rw [hK', add_neg_cancel, QuantumGroup.K_zero, map_one]) ?_ ?_
    · show _ * genericAction D hζ V (QuantumGroup.K D.twoRho) =
        _ • (genericAction D hζ V (QuantumGroup.K D.twoRho) * _)
      rw [hKF, smul_smul, ← Units.val_mul, ← zpow_add, hD.coroot_twoRho,
        show 2 * (D.d i : ℤ) + -((D.d i : ℤ) * 2) = 0 by ring, zpow_zero, Units.val_one, one_smul]
    · show _ * (genericAction D hζ V (QuantumGroup.K D.twoRho) * _) * _ =
        _ • (genericAction D hζ V (QuantumGroup.K D.twoRho) * _)
      rw [← mul_assoc (genericAction D hζ V (QuantumGroup.K (-Finsupp.single i 1))), hK',
        add_comm, ← hK', mul_assoc (genericAction D hζ V (QuantumGroup.K D.twoRho)), hKF,
        mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, hK', neg_add_cancel,
        QuantumGroup.K_zero, map_one, mul_one]
      congr 3
      rw [map_neg, D.rootLattice_coroot_single, D.a_self]
      ring
  have hR' : ∀ v w : V, cR (v ⊗ₜ w) = TensorProduct.comm k V V (R (v ⊗ₜ w)) := fun _ _ => rfl
  have htr : partialTraceRight (cR.toLinearMap * M.toLinearMap.lTensor V) = (A : k) • 1 := by
    refine hscalar _ _ hcF hcK fun Y hY hcomm => eq_smul_one_of_commute_F hζ hcomm ?_
    rw [hY, show M.toLinearMap = genericAction D hζ V (QuantumGroup.K D.twoRho) from rfl,
      partialTraceRight_apply_of_diagonal hζ hV weylVector_mem_weightSpace
        (fun ν => ((s ^ (D.symmetriserGcd * D.weightExponent l ν) : kˣ) : k)) fun ν w hw => by
          show cR _ = _
          rw [hR', hR.apply_of_highest hζ hD weylVector_mem_weightSpace (fun i => by
            rw [genericAction_E]
            exact dividedE_smul_weylVector i one_ne_zero) hw, map_smul]
          rfl]
    rw [hexp, ← Units.val_mul, ← zpow_add, hA, weylTwistExponent, add_comm]
  have htr' : partialTraceRight (cR.symm.toLinearMap * M.toLinearMap.lTensor V) =
      ((A⁻¹ : kˣ) : k) • 1 := by
    have hsymm : ∀ g : Module.End k (V ⊗[k] V), Commute cR.toLinearMap g →
        Commute cR.symm.toLinearMap g := fun g hg => LinearMap.ext fun z => by
      have h := LinearMap.congr_fun hg.eq (cR.symm z)
      simp only [Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
      rw [← h, LinearEquiv.symm_apply_apply]
    refine hscalar _ _ (fun i => hsymm _ (hcF i)) (fun γ => hsymm _ (hcK γ)) fun Y hY hcomm => ?_
    obtain ⟨μ, u, hu0, hu, hFu, hnorm, hrho⟩ := exists_lowest_weylVector hζ (n := n) hD
    have hval : Y u = ((A⁻¹ : kˣ) : k) • u := by
      rw [hY, show M.toLinearMap = genericAction D hζ V (QuantumGroup.K D.twoRho) from rfl,
        partialTraceRight_apply_of_diagonal hζ hV hu
          (fun ν => ((s ^ (-(D.symmetriserGcd * D.weightExponent μ ν)) : kˣ) : k)) fun ν w hw => by
            show cR.symm _ = _
            rw [LinearEquiv.symm_apply_eq, map_smul, hR',
              hR.apply_of_lowest hζ hD hw hu hFu, map_smul, smul_smul, ← Units.val_mul,
              ← zpow_add, D.weightExponent_comm ν, neg_add_cancel, zpow_zero, Units.val_one,
              one_smul]
            rfl]
      rw [hexp, ← Units.val_mul, ← zpow_add, hA, ← zpow_neg, hrho, hnorm, weylTwistExponent]
      congr 3
      ring
    -- the scalar is read off on the highest vector, and is that on `u`
    obtain ⟨b, hb⟩ : ∃ b : k, Y (weylVector D ζ n) = b • weylVector D ζ n := by
      refine exists_eq_smul_weylVector hD ?_
      refine mem_weightSpace_of_K_smul hζ hV fun i => ?_
      have hYK : Commute Y (genericAction D hζ V (QuantumGroup.K (Finsupp.single i 1))) := by
        rw [hY]
        refine (commute_partialTraceRight_of_commute (hsymm _ (hcK (Finsupp.single i 1)))
          (G' := genericAction D hζ V (QuantumGroup.K (-Finsupp.single i 1)))
          (by rw [← map_mul, QuantumGroup.K_mul_K_neg, map_one]) ?_).symm
        exact (show Commute (QuantumGroup.K (Finsupp.single i 1) : GenericQuantumGroup D)
          (QuantumGroup.K D.twoRho) from QuantumGroup.K_comm _ _).map _
      have h := LinearMap.congr_fun hYK.eq (weylVector D ζ n)
      simp only [Module.End.mul_apply, genericAction_K] at h
      rw [← h, (mem_weightSpace.1 weylVector_mem_weightSpace).1 i, map_smul]
    have hY1 := eq_smul_one_of_commute_F hζ hcomm hb
    rw [hY1, LinearMap.smul_apply, Module.End.one_apply] at hval
    rw [hY1, smul_left_injective k hu0 hval]
  let e : EnhancedYangBaxterOperator k V :=
    { R := cR, μ := M, a := A, b := 1
      yangBaxter := hR.yangBaxter hζ hD (isFGenerated_weylModule hζ)
      commute_map := hcK D.twoRho
      partialTrace_R := by rw [mul_one]; exact htr
      partialTrace_R_symm := by rw [mul_one]; exact htr' }
  exact ⟨e, ⟨⟨R, hR, rfl⟩, fun v => (genericAction_K (D := D) (V := V) hζ D.twoRho v :), rfl⟩, rfl⟩

end LusztigSpecialisation

end Canon

end
