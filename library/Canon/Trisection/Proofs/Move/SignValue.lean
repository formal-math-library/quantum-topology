/-
Kuperberg's contraction for the group algebra of the group with two elements.
-/
import Canon.Bridge.Proofs.Kuperberg.CodeValue
import Canon.Lemmas.Kuperberg.Duality
import Canon.Lemmas.Kuperberg.GroupAlgebraCount
import Canon.Trisection.Proofs.Move.PairParity

/-!
# The contraction of a simple code for the group with two elements

It is `2 ^ g` times the number of vectors that satisfy the relations of the upper circles modulo
two.

## Main results

* `HandleCalculus.circleContraction_signGroup`.
-/

open Set Function Module WithConv Canon Canon.Kuperberg

noncomputable section

namespace HandleCalculus

/-- The group algebra of the group with two elements is involutory. -/
instance isInvolutoryHopf_signAlgebra : IsInvolutoryHopf ℂ (MonoidAlgebra ℂ SignGroup) where
  antipode_antipode a := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single c t => simp

/-- It has dimension two. -/
theorem finrank_signAlgebra : finrank ℂ (MonoidAlgebra ℂ SignGroup) = 2 := by
  rw [finrank_eq_card_basis (MonoidAlgebra.basis SignGroup ℂ)]
  rfl

/-- Its dimension is not zero in the field. -/
instance neZero_finrank_signAlgebra : NeZero (finrank ℂ (MonoidAlgebra ℂ SignGroup) : ℂ) :=
  ⟨by rw [finrank_signAlgebra]; norm_num⟩

/-- Its character integral is the sum of the group. -/
theorem characterIntegral_signAlgebra :
    InvolutoryHopf.characterIntegral ℂ (MonoidAlgebra ℂ SignGroup) =
      Hopf.groupSum ℂ SignGroup := by
  classical
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 (fun φ => ?_) |> sub_eq_zero.1
  rw [map_sub, sub_eq_zero, InvolutoryHopf.apply_characterIntegral, Hopf.groupSum, map_sum,
    LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis SignGroup ℂ), Matrix.trace]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [LinearMap.toMatrix_apply, InvolutoryHopf.coregular_apply]
  rw [show MonoidAlgebra.single g (φ (MonoidAlgebra.single g 1)) =
    φ (MonoidAlgebra.single g 1) • MonoidAlgebra.basis SignGroup ℂ g by simp, map_smul]
  simp only [Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
    mul_one]

/-- A list without repetition in which the numbers appear once in all. -/
theorem count_flatten_ofFn {g n : ℕ} {L : Fin g → List (Fin n)} (hnd : ∀ i, (L i).Nodup)
    (hu : ∀ p, ∃! i, p ∈ L i) (p : Fin n) : (List.ofFn L).flatten.count p = 1 := by
  refine List.count_eq_one_of_mem (List.nodup_flatten.2 ⟨?_, ?_⟩) ?_
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    exact hnd i
  · rw [List.pairwise_ofFn]
    exact fun i j hij q hi hj => hij.ne ((hu q).unique hi hj)
  · obtain ⟨i, hi, -⟩ := hu p
    exact List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩

/-- **The contraction for the group with two elements.** -/
theorem circleContraction_signGroup {g g' n : ℕ} (upper : Fin g → List (Fin n))
    (lower : Fin g' → List (Fin n)) (pos : Fin n → Bool)
    (hsimple : CrossingCode.IsSimple ⟨upper, lower, pos⟩) {idx : Fin n → Fin g'}
    (hidx : ∀ i p, p ∈ lower i ↔ idx p = i) :
    circleContraction ℂ (MonoidAlgebra ℂ SignGroup)
        (Module.finBasis ℂ (MonoidAlgebra ℂ SignGroup)) upper lower pos =
      2 ^ g * ((Finset.univ.filter fun u : Fin g' → ZMod 2 =>
        ∀ j, ∑ p ∈ (upper j).toFinset, u (idx p) = 0).card : ℂ) := by
  classical
  have hε : (fun x => decide ((if pos x then (1 : ℤˣ) else -1) = 1)) = pos :=
    funext fun x => by cases pos x <;> simp
  rw [← hε, ← Kuperberg.codeValue_eq_circleContraction,
    Kuperberg.codeValue_eq_of_basis _ (MonoidAlgebra.basis SignGroup ℂ) _ _ _ _ _
      (count_flatten_ofFn hsimple.nodup_lower hsimple.existsUnique_lower)
      (count_flatten_ofFn hsimple.nodup_upper hsimple.existsUnique_upper),
    characterIntegral_signAlgebra,
    show regularTrace ℂ (MonoidAlgebra ℂ SignGroup) = (2 : ℂ) • Hopf.coeffOne ℂ SignGroup from
      LinearMap.ext fun x => by
        rw [regularTrace_apply, LinearMap.smul_apply, smul_eq_mul]
        exact (Kuperberg.trace_mulLeft_groupAlgebra x).trans (by simp),
    ← one_smul ℂ (Hopf.groupSum ℂ SignGroup), Kuperberg.codeValue_smul_smul, one_pow, one_mul,
    Kuperberg.codeValue_groupAlgebra_eq_card_solutions lower _ _ idx hidx]
  refine congrArg _ (congrArg _ (Finset.card_equiv
    (Equiv.piCongrRight fun _ => Multiplicative.toAdd) fun u => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.forall_mem_ofFn_iff,
    signGroup_zpow, Equiv.piCongrRight_apply, Pi.map_apply]
  refine forall_congr' fun j => ?_
  rw [← List.prod_toFinset _ (hsimple.nodup_upper j), ← toAdd_eq_zero, toAdd_prod]

end HandleCalculus

end
