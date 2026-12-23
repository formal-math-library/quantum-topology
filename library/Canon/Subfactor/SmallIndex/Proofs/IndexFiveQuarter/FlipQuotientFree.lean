import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.TwistedPairing
import Canon.Lemmas.Subfactor.Intermediate.Tower

/-!
# A twisted composite has more than the words of its intermediate tower

Let `P ⊆ Q` have index `2` and let a symmetry of a tracial algebra containing `R` fix `P`, preserve
`Q` and be outer there. If two elements of `R` orthogonal to `Q` and to each other have a nonzero
twisted pairing, some element of the fourth relative commutant is no word in the projections of the
intermediate tower. In a free composition every such element is one.

## Main result

* `FarTopology.Subfactor.exists_not_word_of_twist`
-/

open VonNeumannAlgebra (jonesIndex)

namespace FarTopology.Subfactor

open _root_.Subfactor

universe u w

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P Q R S : VonNeumannAlgebra K} {a : ℝ}

/-- **A twisted composite has more than the words.** In an intermediate tower of the composite,
some `q` annihilated on the right by `f 1`, `f 2`, `f 3` has a product with an element of the
fourth relative commutant that is no multiple of `q`. -/
theorem exists_not_word_of_twist (ha : 0 < a)
    (hQ : Q.IsIIOneFactor) (hPQ : P ≤ Q)
    (hQR : Q ≤ R) (h2 : jonesIndex P Q = 2) (hr : jonesIndex Q R = ENNReal.ofReal (a ^ 2))
    (hRS : R ≤ S) (t : (K →L[ℂ] K) →ₗ[ℂ] ℂ) (hτ : S.IsTrace t) {V : K →L[ℂ] K}
    (hV : star V = V) (hVV : V * V = 1) (hVS : ∀ x ∈ S, V * x * V ∈ S)
    (hVP : ∀ x ∈ P, V * x * V = x) (hVQ : ∀ x ∈ Q, V * x * V ∈ Q)
    (houter : ∀ q ∈ Q, (∀ g ∈ Q, g * q = q * (V * g * V)) → q = 0)
    {x y : K →L[ℂ] K} (hx : x ∈ R) (hy : y ∈ R) (hxQ : ∀ q ∈ Q, t (x * q) = 0)
    (hyQ : ∀ q ∈ Q, t (y * q) = 0) (hxy : star x * y = 0)
    (hne : t (star (x * (V * y * V)) * (V * y * V * x)) ≠ 0)
    {B : Type w} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {Q' : ℕ → StarSubalgebra ℂ B}
    {f : ℕ → B} (hJ : IsJonesTower P R T e tr) (hI : IsIntermediateTower P Q R T e tr Q' f) :
    ∃ q z : B, (∀ k, 1 ≤ k → k < 4 → q * f k = 0) ∧ z ∈ relativeCommutant (T 0) (T 4) ∧
      ∀ c : ℂ, q * z ≠ c • q := by
  have hb : 0 < √2 := by positivity
  have h2' : jonesIndex P Q = ENNReal.ofReal ((√2) ^ 2) := by
    rw [h2, Real.sq_sqrt two_pos.le]; norm_num
  obtain ⟨ρ, hs, hρ⟩ :=
    Intermediate.exists_isSequence_of_isIntermediateTower hQ ha hb h2' hr hJ hI
  have hρ0 : ρ 0 = 2 * tr (e 1) := by
    rw [hρ 0, if_pos (by decide : Even 0), Intermediate.tr_e_one_eq hQ hPQ hQR h2' hr hJ,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, mul_pow,
      Real.sq_sqrt two_pos.le]
    congr 1
    field_simp
  obtain ⟨-, -, -, -, -, hQ0, -, -, ι, hι0, hιQ, hιtr⟩ := id hI
  have hRS' : R.toStarSubalgebra ≤ S.toStarSubalgebra := fun _ h => hRS h
  let j : T 1 →⋆ₐ[ℂ] S.toStarSubalgebra :=
    (StarSubalgebra.inclusion hRS').comp (ι.symm : T 1 →⋆ₐ[ℂ] R.toStarSubalgebra)
  have hj : ∀ z : R.toStarSubalgebra, (j (ι z) : K →L[ℂ] K) = z := fun z => by simp [j]
  have htr : ∀ z : T 1, tr (z : B) = t (j z) := fun z => by
    obtain ⟨z, rfl⟩ : ∃ z', ι z' = z := ⟨ι.symm z, ι.apply_symm_apply z⟩
    rw [hj]
    exact hιtr _ (hτ.of_le hRS) z
  have hjP : ∀ p : T 1, (p : B) ∈ T 0 → (j p : K →L[ℂ] K) ∈ P := fun p hp => by
    obtain ⟨z, rfl⟩ : ∃ z', ι z' = p := ⟨ι.symm p, ι.apply_symm_apply p⟩
    rw [hj]
    exact (hι0 z).1 hp
  have hjQ : ∀ p : T 1, (p : B) ∈ Q' 0 → (j p : K →L[ℂ] K) ∈ Q := fun p hp => by
    obtain ⟨z, rfl⟩ : ∃ z', ι z' = p := ⟨ι.symm p, ι.apply_symm_apply p⟩
    rw [hj]
    exact (hιQ z).1 hp
  let c : S.toStarSubalgebra → S.toStarSubalgebra := fun z => ⟨V * z * V, hVS z z.2⟩
  have hc : ∀ z, c (c z) = z := fun z => Subtype.ext <| by
    show V * (V * z * V) * V = z
    rw [← mul_assoc, ← mul_assoc, hVV, one_mul, mul_assoc, hVV, mul_one]
  let s : S.toStarSubalgebra ≃⋆ₐ[ℂ] S.toStarSubalgebra :=
    { toFun := c
      invFun := c
      left_inv := hc
      right_inv := hc
      map_mul' := fun z w => Subtype.ext <| by
        show V * (z * w) * V = V * z * V * (V * w * V)
        simp only [← mul_assoc]
        rw [mul_assoc (V * (z : K →L[ℂ] K)) V V, hVV, mul_one]
      map_add' := fun z w => Subtype.ext <| by
        show V * (z + w) * V = V * z * V + V * w * V
        rw [mul_add, add_mul]
      map_star' := fun z => Subtype.ext <| by
        show V * star (z : K →L[ℂ] K) * V = star (V * z * V)
        rw [star_mul, star_mul, hV, mul_assoc]
      map_smul' := fun d z => Subtype.ext <| by
        show V * (d • (z : K →L[ℂ] K)) * V = d • (V * z * V)
        rw [mul_smul_comm, smul_mul_assoc] }
  have hs' : ∀ z : S.toStarSubalgebra, (s z : K →L[ℂ] K) = V * z * V := fun _ => rfl
  obtain ⟨n, p, q, hpq, -⟩ := (hs.intermediate 0).exists_basis
  have horth : ∀ {w : K →L[ℂ] K} (hw : w ∈ R), (∀ g ∈ Q, t (w * g) = 0) →
      Intermediate.expect tr (Q' 0) (ι ⟨w, hw⟩ : B) = 0 := fun {w} hw h0 =>
    hpq.expect_eq hJ.isAlgebraic (ι _).2 (zero_mem _) fun g hg => by
      rw [zero_mul, map_zero]
      refine ((htr (ι ⟨w, hw⟩ * ⟨g, hQ0 hg⟩)).trans ?_).symm
      rw [map_mul, MulMemClass.coe_mul, hj]
      exact h0 _ (hjQ _ hg)
  have hxy' : star (ι ⟨x, hx⟩ : B) * (ι ⟨y, hy⟩ : B) = 0 := by
    have h0 : star (⟨x, hx⟩ : R.toStarSubalgebra) * ⟨y, hy⟩ = 0 := Subtype.ext hxy
    simpa [map_star] using congrArg (fun z => ((ι z : T 1) : B)) h0
  obtain ⟨q', z, hqf, hz, hne'⟩ := exists_mul_ne_smul_of_twist hJ.isAlgebraic j s
    (fun w hw => Subtype.ext (by rw [hs', hVP _ (hjP w hw)])) hs hρ0 hc
    (t.comp S.toStarSubalgebra.toSubalgebra.val.toLinearMap)
    (fun w _ ξ => hτ.mul_comm (j w).2 ξ.2)
    (fun ξ => by
      have hm := hτ.traceExpectation_mem (hPQ.trans (hQR.trans hRS)) ξ.2
      refine ⟨_, (hι0 ⟨_, (hPQ.trans hQR) hm⟩).2 hm, fun w hw => ?_⟩
      refine (htr (w * ι _)).trans ?_
      rw [map_mul, MulMemClass.coe_mul, hj, hτ.mul_comm (j w).2 ((hPQ.trans (hQR.trans hRS)) hm)]
      exact (hτ.traceExpectation_mul (hPQ.trans (hQR.trans hRS)) ξ.2 (hjP w hw)).trans
        (hτ.mul_comm ξ.2 (j w).2))
    (fun w hw => ⟨ι ⟨_, hQR (hVQ _ (hjQ w hw))⟩, (hιQ _).2 (hVQ _ (hjQ w hw)),
      Subtype.ext (by rw [hs', hj])⟩)
    (fun w hw h => Subtype.ext <| houter _ (hjQ w hw) fun g hg => by
      have hg' := congrArg Subtype.val (h (ι ⟨g, hQR hg⟩) ((hιQ _).2 hg))
      simpa [hs', hj] using hg')
    (x := ι ⟨x, hx⟩) (y := ι ⟨y, hy⟩) (horth hx hxQ) (horth hy hyQ) hxy'
    (by simpa [hs', hj] using hne)
  exact ⟨q', z, hqf, hz, hne'⟩

end FarTopology.Subfactor
