import Canon.Subfactor.Witnesses.RelativeCommutantLattice
import Canon.Lemmas.LambdaLattice.OfCommutingSquares
import Canon.Lemmas.Subfactor.TowerExtremal
import Canon.Lemmas.Subfactor.TowerLeftExpectation

/-!
# The lattice of relative commutants of an extremal inclusion is tracial

For the Jones tower of an extremal inclusion of factors of type II₁ of finite index, the trace of
the tower is a trace of the λ-lattice of commuting squares of the relative commutants: the
vertical expectations preserve it, as the horizontal ones always do. So the lattice of relative
commutants of an extremal inclusion is the λ-lattice of commuting squares under a tracial
λ-lattice, the standard invariant of Popa.

The vertical expectation at the level `0` preserves the trace by extremality. From there the
property climbs the tower: if the expectation at the level `i` preserves the trace, then
`tr (w * e (i + 1)) = τ * tr w` for `w` in `(T (i + 1))' ∩ T j`, and the Jones projection
`e (i + 1)`, which implements the expectation at the level `i + 1`, carries the property to that
level.

## Main statements

* `Subfactor.Tower.tr_lexp_of_isExtremal`: the vertical expectations of a Jones tower of an
  extremal inclusion preserve the trace.
* `Subfactor.Tower.isTrace_lattice`: the trace of the tower is a trace of the lattice of
  relative commutants.
* `Subfactor.Tower.exists_lambdaLattice_of_isExtremal`: the lattice of relative commutants is
  the λ-lattice of commuting squares under a tracial λ-lattice.
* `Subfactor.Tower.eq_latticeTr_of_isTrace`: the only functional that can be a trace of the
  lattice of relative commutants is the trace of the tower.
-/

universe u v

namespace Subfactor

namespace Tower

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### The vertical expectations and the trace -/

/-- If the vertical expectation at the level `i` preserves the trace, then the trace has the
Markov property for `e (i + 1)` on the commutant of `T (i + 1)`:
`tr (w * e (i + 1)) = τ * tr w` for `w` in `(T (i + 1))' ∩ T j`. -/
theorem tr_mul_e_succ_of_tr_lexp (h : IsAlgebraicJonesTower T e tr) {i : ℕ}
    (hi : ∀ x : B, (∃ j, x ∈ relativeCommutant (T i) (T j)) → tr (lexp T e tr i x) = tr x)
    {w : B} {j : ℕ} (hw : w ∈ relativeCommutant (T (i + 1)) (T j)) :
    tr (w * e (i + 1)) = tr (e 1) * tr w := by
  have hw' := mem_relativeCommutant_iff.1 hw
  have hwe : w * e (i + 1) ∈ relativeCommutant (T i) (T (max j (i + 2))) :=
    mem_relativeCommutant_iff.2
      ⟨mul_mem (h.mono_le (le_max_left _ _) hw'.1) (h.mono_le (le_max_right _ _) (h.e_mem i)),
        fun s hs => by
          rw [← mul_assoc, hw'.2 s (h.mono i hs), mul_assoc, ← h.e_commute i hs, mul_assoc]⟩
  rw [← hi _ ⟨_, hwe⟩, lexp_mul_left h hw'.2 (fun s hs => (h.e_commute i hs).symm), lexp_e h i,
    mul_smul_comm, mul_one, map_smul, smul_eq_mul]

/-- If the vertical expectation at the level `i` preserves the trace, then so does the vertical
expectation at the level `i + 1`. -/
theorem tr_lexp_succ_of_tr_lexp (h : IsAlgebraicJonesTower T e tr) {i : ℕ}
    (hi : ∀ x : B, (∃ j, x ∈ relativeCommutant (T i) (T j)) → tr (lexp T e tr i x) = tr x)
    {x : B} {j : ℕ} (hx : x ∈ relativeCommutant (T (i + 1)) (T j)) :
    tr (lexp T e tr (i + 1) x) = tr x := by
  have hx1 : x ∈ relativeCommutant (T (i + 1)) (T (max j (i + 2))) :=
    mem_relativeCommutant_of_le le_rfl (h.mono_le (le_max_left _ _)) hx
  have hx' := mem_relativeCommutant_iff.1 hx1
  have hy : lexp T e tr (i + 1) x ∈ relativeCommutant (T (i + 1)) (T (max j (i + 2))) :=
    mem_relativeCommutant_of_le (h.mono (i + 1)) le_rfl
      (lexp_mem_relativeCommutant h (le_max_right _ _) hx1)
  have he : e (i + 1) ∈ T (max j (i + 2)) := h.mono_le (le_max_right _ _) (h.e_mem i)
  have h1 : tr (e 1) * tr (lexp T e tr (i + 1) x) = tr (e 1) * tr x := by
    rw [← tr_mul_e_succ_of_tr_lexp h hi hy, ← tr_mul_e_succ_of_tr_lexp h hi hx1,
      ← e_mul_mul_e_eq_lexp h hx'.2,
      h.tr_mul_comm (max j (i + 2)) _ (mul_mem he hx'.1) _ he, ← mul_assoc, h.e_mul_self i,
      h.tr_mul_comm (max j (i + 2)) _ he _ hx'.1]
  exact mul_left_cancel₀ h.tau_ne_zero h1

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The vertical expectation at the level `0` of a Jones tower of an extremal inclusion
preserves the trace. -/
theorem tr_lexp_zero_of_isExtremal (hJ : IsJonesTower N M T e tr) (hext : IsExtremal N M)
    {x : B} {j : ℕ} (hx : x ∈ relativeCommutant (T 0) (T j)) :
    tr (lexp T e tr 0 x) = tr x := by
  have h := hJ.isAlgebraic
  obtain ⟨n, a, b, hab, hab'⟩ := exists_isBasisPair_of_isExtremal hJ hext
  have hE := isTraceExpectation_sum_mul_mul h hab hab'
    (exists_eq_smul_one_of_mem_relativeCommutant_zero hJ) j
  have h1 := (hE.apply_mem x hx).2 1 (one_mem _)
  rw [one_mul, one_mul] at h1
  rw [lexp_apply h (show IsBasisPairAt T e 0 a b from hab) (mem_relativeCommutant_iff.1 hx).2]
  exact h1

/-- **The vertical expectations of a Jones tower of an extremal inclusion preserve the
trace.** -/
theorem tr_lexp_of_isExtremal (hJ : IsJonesTower N M T e tr) (hext : IsExtremal N M) (i : ℕ)
    {x : B} {j : ℕ} (hx : x ∈ relativeCommutant (T i) (T j)) :
    tr (lexp T e tr i x) = tr x := by
  have key : ∀ i, ∀ x : B, (∃ j, x ∈ relativeCommutant (T i) (T j)) →
      tr (lexp T e tr i x) = tr x := by
    intro i
    induction i with
    | zero =>
      rintro x ⟨j, hx⟩
      exact tr_lexp_zero_of_isExtremal hJ hext hx
    | succ i ih =>
      rintro x ⟨j, hx⟩
      exact tr_lexp_succ_of_tr_lexp hJ.isAlgebraic ih hx
  exact key i x ⟨j, hx⟩

/-! ### The trace of the lattice of relative commutants -/

/-- The trace of a tower on the union of its relative commutants. -/
noncomputable def latticeTr (T : ℕ → StarSubalgebra ℂ B) (tr : B →ₗ[ℂ] ℂ) :
    relativeCommutantUnion T →ₗ[ℂ] ℂ :=
  tr.comp (StarSubalgebra.subtype (relativeCommutantUnion T)).toAlgHom.toLinearMap

/-- The trace on the union of the relative commutants is the trace of the tower. -/
theorem latticeTr_apply (x : relativeCommutantUnion T) : latticeTr T tr x = tr (x : B) :=
  rfl

/-- **The trace of a Jones tower of an extremal inclusion is a trace of its lattice of relative
commutants**: all the horizontal and vertical expectations preserve it. -/
theorem isTrace_lattice (hJ : IsJonesTower N M T e tr) (hext : IsExtremal N M) :
    (lattice hJ).IsTrace (latticeTr T tr) where
  tr_one := hJ.isAlgebraic.tr_one
  tr_mul_comm x y := by
    have h := hJ.isAlgebraic
    obtain ⟨j, hj⟩ := (mem_iSup_relativeCommutant_iff h).1 x.2
    obtain ⟨l, hl⟩ := (mem_iSup_relativeCommutant_iff h).1 y.2
    exact h.tr_mul_comm (max j l) x
      (h.mono_le (le_max_left j l) (mem_of_mem_relativeCommutant hj)) y
      (h.mono_le (le_max_right j l) (mem_of_mem_relativeCommutant hl))
  tr_star_mul_self_pos x hx := by
    have h := hJ.isAlgebraic
    obtain ⟨j, hj⟩ := (mem_iSup_relativeCommutant_iff h).1 x.2
    exact h.tr_star_mul_self_pos j x (mem_of_mem_relativeCommutant hj)
      fun h0 => hx (Subtype.ext h0)
  tr_condR i j x :=
    tr_cexp hJ.isAlgebraic (mem_of_mem_relativeCommutant (mem_latticeAlg.1 x.2))
  tr_condL i j x := tr_lexp_of_isExtremal hJ hext i (mem_latticeAlg.1 x.2)

/-- **The lattice of relative commutants of an extremal inclusion is tracial.** For a Jones
tower of an extremal inclusion of factors of type II₁, the λ-lattice of commuting squares of the
relative commutants is the one under a tracial λ-lattice, whose trace is the trace of the
tower. -/
theorem exists_lambdaLattice_of_isExtremal (hJ : IsJonesTower N M T e tr)
    (hext : IsExtremal N M) :
    ∃ L : LambdaLattice (relativeCommutantUnion T),
      L.toCommutingSquareLattice = lattice hJ ∧
        ∀ x : relativeCommutantUnion T, L.tr x = tr (x : B) :=
  ⟨(isTrace_lattice hJ hext).toLambdaLattice,
    (isTrace_lattice hJ hext).toCommutingSquareLattice_toLambdaLattice, fun _ => rfl⟩

/-- The only functional that can be a trace of the lattice of relative commutants of a Jones
tower is the trace of the tower: the horizontal expectations, which preserve both, lead every
element down to a scalar. -/
theorem eq_latticeTr_of_isTrace (hJ : IsJonesTower N M T e tr)
    {tr' : relativeCommutantUnion T →ₗ[ℂ] ℂ} (h' : (lattice hJ).IsTrace tr') :
    tr' = latticeTr T tr := by
  have h := hJ.isAlgebraic
  have key : ∀ n, ∀ x ∈ (lattice hJ).alg 0 n, tr' x = tr (x : B) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [(lattice hJ).alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h'.tr_one]
      show c • (1 : ℂ) = tr (c • (1 : B))
      rw [map_smul, h.tr_one]
    | succ n ih =>
      intro x hx
      rw [← h'.tr_condR 0 n ⟨x, hx⟩, ih _ ((lattice hJ).condR 0 n ⟨x, hx⟩).2]
      exact tr_cexp h (mem_of_mem_relativeCommutant (mem_latticeAlg.1 hx))
  ext x
  obtain ⟨n, hn⟩ := (lattice hJ).exists_mem_alg x
  exact key n x hn

end Tower

end Subfactor
