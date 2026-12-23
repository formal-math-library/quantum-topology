import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ConjugateLabelling
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LineColour

/-!
# The eigenvalue of a component coloured by the threaded Chebyshev polynomial

For odd `r`, a component of a closed braid, or of a word conjugate to one, coloured by the powers of
the two-dimensional module
threaded by `C r` scales the weighted trace of the link without it by the power of `q` of its
framing times the product of the powers of the other colours by linking numbers plus its inverse.

## Main results

* `Canon.UnrolledWeightModule.closedTrace_chebyshev_eigen`
-/

noncomputable section

open CategoryTheory MonoidalCategory Polynomial

namespace Canon.UnrolledWeightModule

open ADO UnrolledQuantumGroup BraidWord BraidGroup

variable {r : ℕ} [r.AtLeastTwo]

omit [r.AtLeastTwo] in
theorem qPow_sum {ι : Type*} (s : Finset ι) (x : ι → ℂ) :
    qPow r (∑ i ∈ s, x i) = ∏ i ∈ s, qPow r (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, qPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, qPow_add, ih]

/-- The label of a component, the further one at the component `K`. -/
def componentLabel {N : ℕ} (K i : Fin N) : Option (Fin N) :=
  if i = K then none else some i

variable {F : SpatialFramedLink} {n : ℕ} {w : BraidWord (n + 1)}
  {f : Fin (n + 1) → Fin F.numComponents} {V : Fin F.numComponents → UnrolledWeightModule r}
  {g : Fin F.numComponents → ℂ}

omit [r.AtLeastTwo] in
/-- The sum over the crossings of the weights of a line on one component of a closed braid. -/
theorem crossingLabelSum_lineWeight (h : IsConjugateLabelling w F f)
    (K : Fin F.numComponents) (k : ℤ) :
    crossingLabelSum (lineWeight (r := r) g k) w (componentLabel K ∘ f) =
      F.linkingMatrix K K * (((k : ℂ) * r) * (k * r) / 2) +
        (k : ℂ) * ∑ j ∈ Finset.univ.erase K, F.linkingMatrix j K * (r * g j) := by
  classical
  rw [h.crossingLabelSum_eq (lineWeight_comm g k), ← Finset.add_sum_erase _ _ (Finset.mem_univ K)]
  have hK : ∑ l, F.linkingMatrix K l •
      lineWeight (r := r) g k (componentLabel K K) (componentLabel K l) =
      F.linkingMatrix K K * (((k : ℂ) * r) * (k * r) / 2) +
        ∑ j ∈ Finset.univ.erase K, (k : ℂ) * (F.linkingMatrix j K * (r * g j)) / 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ K)]
    refine congrArg₂ (· + ·) (by simp [componentLabel, lineWeight])
      (Finset.sum_congr rfl fun j hj => ?_)
    rw [(SpatialFramedLink.isSymm_linkingMatrix F).apply j K]
    simp [componentLabel, (Finset.mem_erase.1 hj).1, lineWeight]
    ring
  have hj : ∀ j ∈ Finset.univ.erase K, ∑ l, F.linkingMatrix j l •
      lineWeight (r := r) g k (componentLabel K j) (componentLabel K l) =
      (k : ℂ) * (F.linkingMatrix j K * (r * g j)) / 2 := fun j hj => by
    rw [Finset.sum_eq_single K]
    · simp [componentLabel, (Finset.mem_erase.1 hj).1, lineWeight]
      ring
    · intro l _ hl
      simp [componentLabel, (Finset.mem_erase.1 hj).1, hl, lineWeight]
    · simp
  rw [hK, Finset.sum_congr rfl hj, add_assoc, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  ring

/-- A choice on the strands of one component that the word fixes is constant on it. -/
theorem eq_of_topColours_eq (h : IsConjugateLabelling w F f) (S : Fin (n + 1) → Bool)
    (hS : topColours S (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) = S)
    {a b : Fin (n + 1)} (hab : f a.rev = f b.rev) : S a = S b := by
  have hstep : ∀ q, S (toPerm (ofWord w) q).rev = S q.rev := fun q => by
    rw [← topColours_map_rev w S q, hS]
  have hpow : ∀ (i : ℕ) q, S ((toPerm (ofWord w) ^ i) q).rev = S q.rev := fun i q => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  obtain ⟨i, -, hi⟩ := ((h.apply_eq_iff _ _).1 hab).exists_pow_eq'
  rw [← Fin.rev_rev b, ← hi, hpow, Fin.rev_rev]

/-- **A component coloured by the threaded Chebyshev polynomial is deleted with an eigenvalue.** -/
theorem closedTrace_chebyshev_eigen (hodd : Odd r) (h : IsConjugateLabelling w F f)
    (hV : ∀ j, weightDegree (QuotientAddGroup.mk (g j)) (V j)) (K : Fin F.numComponents)
    (hw : topColours ((componentLabel K ∘ f) ∘ Fin.rev)
      (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
        (componentLabel K ∘ f) ∘ Fin.rev) :
    ∑ j ∈ Finset.range ((Chebyshev.C ℂ (r : ℤ)).natDegree + 1), (Chebyshev.C ℂ (r : ℤ)).coeff j *
        closedTrace (withColour V (doubletPower r j)) _ _ hw =
      qPow r ((r : ℂ) * r / 2) ^ F.linkingMatrix K K *
        ((∏ j ∈ Finset.univ.erase K, qPow r (r * g j) ^ F.linkingMatrix j K) +
          (∏ j ∈ Finset.univ.erase K, qPow r (r * g j) ^ F.linkingMatrix j K)⁻¹) *
        closedTrace (withColour V (doubletPower r 0)) _ _ hw := by
  classical
  have hzero : closedTrace (withColour V (lineModule r 0)) _ _ hw =
      closedTrace (withColour V (doubletPower r 0)) _ _ hw :=
    closedTrace_withColour_iso V _ _ hw lineModuleZeroIso
  have hline : ∀ k : ℤ, k * k = 1 → closedTrace (withColour V (lineModule r k)) _ _ hw =
      qPow r ((r : ℂ) * r / 2) ^ F.linkingMatrix K K *
        (∏ j ∈ Finset.univ.erase K, qPow r (r * g j) ^ F.linkingMatrix j K) ^ k *
          closedTrace (withColour V (doubletPower r 0)) _ _ hw := fun k hk => by
    rw [closedTrace_lineModule k hV w (componentLabel K ∘ f) hw, hzero,
      crossingLabelSum_lineWeight h K k]
    refine congrArg (· * _) ?_
    obtain ⟨m, hm⟩ := hodd
    have hσ : qPow r (-((k : ℂ) * r)) ^ (r - 1) = 1 := by
      rw [← qPow_nat_mul, show (((r - 1 : ℕ) : ℂ) * -((k : ℂ) * r)) =
        (0 : ℂ) + 2 * r * ((-(m * k) : ℤ) : ℂ) by
          rw [show r - 1 = 2 * m by omega]; push_cast; ring, qPow_add_two_mul, qPow_zero]
    rw [pow_mul, hσ, one_pow, mul_one, qPow_add, qPow_int_mul, qPow_int_mul, qPow_sum]
    refine congrArg₂ (· * ·) (congrArg (qPow r · ^ _) ?_) ?_
    · have hk' : (k : ℂ) * k = 1 := by exact_mod_cast hk
      linear_combination ((r : ℂ) * r / 2) * hk'
    · exact congrArg (· ^ k) (Finset.prod_congr rfl fun j _ => qPow_int_mul r _ _)
  rw [closedTrace_chebyshev V _ _ hw ?_ ?_, hline 1 (by norm_num), hline (-1) (by norm_num),
    zpow_one, zpow_neg_one]
  · ring
  · obtain ⟨p, hp⟩ := h.surjective K
    exact ⟨p.rev, by simp [componentLabel, hp]⟩
  · intro S _ hS a b ha hb
    refine eq_of_topColours_eq h S hS ?_
    have hK : ∀ i, componentLabel K i = none → i = K := fun i hi => by
      by_contra hne
      simp [componentLabel, hne] at hi
    exact (hK _ ha).trans (hK _ hb).symm

end Canon.UnrolledWeightModule
