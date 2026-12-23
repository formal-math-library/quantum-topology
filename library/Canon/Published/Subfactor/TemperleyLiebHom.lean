/-
The homomorphism of the Temperley–Lieb algebras into the higher relative commutants of a
subfactor that is given by the Jones projections.
-/
import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.RenormalizedProjection

/-!
# The Temperley–Lieb algebras in a Jones tower

Let `T`, `e`, `tr` be the Jones tower of an inclusion `N ⊆ M` of factors of type II₁ of finite
index, and let `δ` be the square root of the index. The multiples `δ • e i` of the Jones
projections satisfy the relations of the diagrams that join two neighbouring strands by a cup
and a cap, when a closed loop is worth `δ`. So every Temperley–Lieb diagram on `n` strands, and
every combination of such diagrams, has a value in the relative commutant `(T 0)' ∩ T n`, and
stacking diagrams multiplies the values.

## Main definition

* `Published.Subfactor.temperleyLiebHom h n`: this homomorphism from the Temperley–Lieb algebra
  on `n` strands to `(T 0)' ∩ T n`.
-/

namespace Published.Subfactor

open _root_.Subfactor TemperleyLiebB

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The renormalised Jones projection `δ • e (i + 1)` lies in the relative commutant
`(T 0)' ∩ T n` for `i + 1 < n`. -/
theorem renormalizedProjection_mem_relativeCommutant (h : IsJonesTower N M T e tr) {i n : ℕ}
    (hi : i + 1 < n) :
    (renormalizedProjection h (i + 1) : B) ∈ relativeCommutant (T 0) (T n) := by
  refine ⟨fun x hx => ?_, h.isAlgebraic.mono_le hi (renormalizedProjection h (i + 1)).2⟩
  have hx' : x ∈ T 0 := by
    rcases hx with hx | hx
    · exact hx
    · simpa using star_mem (show star x ∈ T 0 from hx)
  change x * (jonesDelta N M : ℂ) • e (i + 1) = (jonesDelta N M : ℂ) • e (i + 1) * x
  rw [mul_smul_comm, smul_mul_assoc, h.isAlgebraic.e_commute_of_le (Nat.zero_le i) hx']

/-- There is a homomorphism from the Temperley–Lieb algebra on `n` strands, with the square root
of the index as the value of a loop, to `(T 0)' ∩ T n` that sends the generators to the
renormalised Jones projections. -/
theorem exists_algHom_gen (h : IsJonesTower N M T e tr) (n : ℕ) :
    ∃ f : TL ℂ (jonesDelta N M : ℂ) n →ₐ[ℂ] relativeCommutant (T 0) (T n),
      ∀ (i : ℕ) (hi : i + 1 < n),
        (f (TL.gen ℂ (jonesDelta N M : ℂ) i hi) : B) = renormalizedProjection h (i + 1) := by
  have hd : (jonesDelta N M : ℂ) * (jonesDelta N M : ℂ) * tr (e 1) = 1 := by
    rw [← Complex.ofReal_mul, jonesDelta, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    exact h.toReal_jonesIndex_mul_tr_e
  let a : ℕ → relativeCommutant (T 0) (T n) := fun i =>
    if hi : i + 1 < n then ⟨_, renormalizedProjection_mem_relativeCommutant h hi⟩ else 0
  have ha : ∀ i, i + 1 < n → (a i : B) = (jonesDelta N M : ℂ) • e (i + 1) := fun i hi => by
    simp only [a, dif_pos hi]
    rfl
  have hbraid : ∀ i j : ℕ, (i = j + 1 ∨ j = i + 1) →
      e (i + 1) * e (j + 1) * e (i + 1) = tr (e 1) • e (i + 1) := by
    rintro i j (rfl | rfl)
    · exact h.isAlgebraic.e_succ_mul_e_mul_e_succ j
    · exact h.isAlgebraic.e_mul_e_succ_mul_e i
  obtain ⟨f, hf⟩ : ∃ f : TL ℂ (jonesDelta N M : ℂ) n →ₐ[ℂ] relativeCommutant (T 0) (T n),
      ∀ (i : ℕ) (hi : i + 1 < n), f (TL.gen ℂ (jonesDelta N M : ℂ) i hi) = a i := by
    refine TL.exists_algHom_of_relations a (fun i hi => Subtype.ext ?_)
      (fun i j hi hj hij => Subtype.ext ?_) (fun i j hi hj hij => Subtype.ext ?_)
    · change (a i : B) * a i = (jonesDelta N M : ℂ) • (a i : B)
      rw [ha i hi, smul_mul_smul_comm, h.isAlgebraic.e_mul_self, smul_smul]
    · change (a i : B) * a j * a i = a i
      rw [ha i hi, ha j hj, smul_mul_smul_comm, smul_mul_smul_comm, hbraid i j hij, smul_smul,
        mul_right_comm _ _ (tr (e 1)), hd, one_mul]
    · change (a i : B) * a j = a j * a i
      rw [ha i hi, ha j hj, smul_mul_smul_comm, smul_mul_smul_comm,
        h.isAlgebraic.e_mul_comm (Nat.succ_pos i) (by omega)]
  exact ⟨f, fun i hi => (congrArg Subtype.val (hf i hi)).trans (ha i hi)⟩

/-- The *Temperley–Lieb homomorphism* of the Jones tower `T`, `e`, `tr` of an inclusion `N ⊆ M`
of factors of type II₁ of finite index. It is the homomorphism of unital algebras from the
Temperley–Lieb algebra on `n` strands, in which a closed loop is worth the square root `δ` of the
index `[M : N]`, to the relative commutant `(T 0)' ∩ T n` that sends the generator with a cup and
a cap on the strands `i` and `i + 1` to the renormalised Jones projection `δ • e (i + 1)`. The
generators generate the algebra, so these values determine the homomorphism; the image of a
diagram is the value of this diagram in the tower.

See more: banica-principles-operator-algebras p.307
See more: jones-planar-algebras-i p.82
Convention: a loop is worth Jones's `δ = [M : N]^(1/2)`, with which his relations (4.1.8) are those of the diagrams, not the index as in Banica; strands are numbered from `0`; injective for every `n` if the index is at least `4`, but not below, where Banica's inclusion is to be read as this homomorphism. -/
noncomputable def temperleyLiebHom (h : IsJonesTower N M T e tr) (n : ℕ) :
    TL ℂ (jonesDelta N M : ℂ) n →ₐ[ℂ] relativeCommutant (T 0) (T n) :=
  (exists_algHom_gen h n).choose

end Published.Subfactor
