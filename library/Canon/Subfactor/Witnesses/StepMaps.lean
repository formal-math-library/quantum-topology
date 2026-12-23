import Canon.Subfactor.Witnesses.OperatorMatrix
import Canon.Lemmas.Subfactor.PimsnerPopa
import Canon.Lemmas.VonNeumann.RelativeDixmier

/-!
# The step maps between matrix amplifications over a subfactor

Let `E` be a conditional expectation of `M` onto `N` with a Pimsner–Popa basis `b` indexed by
`κ`. For an index type `ι` this file studies two maps between operator matrices:

* `MatrixAmplification.stepHom`, the map `Λ` of the `ι × ι` matrices over `M` into the
  `(ι × κ) × (ι × κ)` matrices over `N` with entries `E (star (b j) * T i i' * b l)`; it is a
  star-homomorphism (not unital), injective on the matrices over `N`;
* `MatrixAmplification.stepExp`, the map `Φ` back, with entries
  `r⁻¹ • ∑ j l, E (b j * Y (i, j) (i', l) * star (b l))`; it is a bimodule map over the matrices
  over `N` and a left inverse of `Λ` there, when `∑ j, b j * star (b j) = r`.

The corner of the larger matrices under `Λ 1` has a finite quasi-basis for `Λ ∘ Φ`
(`MatrixAmplification.exists_quasiBasis_stepExp`).

They model the passage from a bimodule `X` to `X ⊗_N M` on coordinates. The normalised traces of
the two matrix algebras are related by `t' (Λ T) = (r / card κ) * t T` and, on the corner of
`Λ 1`, `t (Φ Y) = (card κ / r) * t' Y`.

The last section packages the induction: `MatrixAmplification.IsFiniteIndexHom N v θ` says that
`θ` maps `N` into a corner of the matrices over `N` with an expectation of finite index (the
hypotheses of `VonNeumannAlgebra.exists_simple_decomposition`); it holds for the diagonal
embedding into the `1 × 1` matrices (`MatrixAmplification.isFiniteIndexHom_diag`) and passes from
`θ` to `Λ ∘ θ` (`MatrixAmplification.IsFiniteIndexHom.stepHom`).
-/

namespace Subfactor.IsQuasiBasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
variable {κ : Type*} [Fintype κ] {b : κ → H →L[ℂ] H}

/-- Contraction of two coefficients of a Pimsner–Popa basis:
`∑ m, E (x * b m) * E (star (b m) * y) = E (x * y)`. -/
theorem sum_map_mul_map (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    ∑ m, E (x * b m) * E (star (b m) * y) = E (x * y) := by
  have h1 : ∀ m ∈ Finset.univ,
      E (x * b m) * E (star (b m) * y) = E (x * (b m * E (star (b m) * y))) := by
    intro m _
    rw [← mul_assoc, hE.map_mul_right (mul_mem hx (hb.mem m))
      (hE.map_mem (mul_mem (star_mem (hb.mem m)) hy))]
  rw [Finset.sum_congr rfl h1, ← hE.map_sum _ fun m _ => mul_mem hx (mul_mem (hb.mem m)
    (hE.map_mem' (mul_mem (star_mem (hb.mem m)) hy))), ← Finset.mul_sum, hb.expansion hy]

/-- Absorbing a basis expansion on the left of a product under the expectation:
`∑ j, E (b j * E (star (b j) * x) * z) = E (x * z)`. -/
theorem sum_map_mul_map_mul (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {x z : H →L[ℂ] H} (hx : x ∈ M) (hz : z ∈ M) :
    ∑ j, E (b j * E (star (b j) * x) * z) = E (x * z) := by
  rw [← hE.map_sum _ fun j _ => mul_mem (mul_mem (hb.mem j)
    (hE.map_mem' (mul_mem (star_mem (hb.mem j)) hx))) hz, ← Finset.sum_mul, hb.expansion hx]

/-- Absorbing a basis expansion on the right of a product under the expectation:
`∑ l, E (z * E (x * b l) * star (b l)) = E (z * x)`. -/
theorem sum_map_mul_map_mul_star (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {x z : H →L[ℂ] H} (hx : x ∈ M) (hz : z ∈ M) :
    ∑ l, E (z * E (x * b l) * star (b l)) = E (z * x) := by
  rw [← hE.map_sum _ fun l _ => mul_mem (mul_mem hz
    (hE.map_mem' (mul_mem hx (hb.mem l)))) (star_mem (hb.mem l))]
  simp only [mul_assoc]
  rw [← Finset.mul_sum, hb.expansion_right hE hx]

end Subfactor.IsQuasiBasis

namespace MatrixAmplification

open Subfactor

variable {H K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {v : ι → H →L[ℂ] K} {v' : ι × κ → H →L[ℂ] K'}
variable {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {b : κ → H →L[ℂ] H}
  {r : ℝ}

/-- The matrices over a von Neumann algebra grow with the algebra. -/
theorem matrices_mono (hv : IsIsometryFamily v) (h : N ≤ M) : matrices v N ≤ matrices v M :=
  fun _ hT => (mem_matrices_iff hv).2 fun i j => h ((mem_matrices_iff hv).1 hT i j)

/-- The entries of a matrix over `M` lie in `M`. -/
theorem entry_mem (hv : IsIsometryFamily v) {T : K →L[ℂ] K} (hT : T ∈ matrices v M) (i j : ι) :
    entry v i j T ∈ M :=
  (mem_matrices_iff hv).1 hT i j

section StepHom

/-- The homomorphism `Λ` of the `ι × ι` matrices over `M` into the `(ι × κ) × (ι × κ)` matrices
over `N` attached to a Pimsner–Popa basis `b` of `M` over `N`: the entry of `Λ T` at
`((i, j), (i', l))` is `E (star (b j) * T i i' * b l)`. -/
noncomputable def stepHom (v : ι → H →L[ℂ] K) (v' : ι × κ → H →L[ℂ] K')
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (b : κ → H →L[ℂ] H) (T : K →L[ℂ] K) : K' →L[ℂ] K' :=
  ofEntries v' fun p q => E (star (b p.2) * entry v p.1 q.1 T * b q.2)

/-- The entries of `Λ T`. -/
theorem entry_stepHom (hv' : IsIsometryFamily v') (T : K →L[ℂ] K) (p q : ι × κ) :
    entry v' p q (stepHom v v' E b T) = E (star (b p.2) * entry v p.1 q.1 T * b q.2) :=
  entry_ofEntries hv' _ p q

omit [DecidableEq κ] in
/-- The products `star (b j) * x * b l` lie in `M`. -/
theorem star_mul_mul_mem (hb : IsQuasiBasis M E b) {x : H →L[ℂ] H} (hx : x ∈ M) (j l : κ) :
    star (b j) * x * b l ∈ M :=
  mul_mem (mul_mem (star_mem (hb.mem j)) hx) (hb.mem l)

/-- `Λ` maps the matrices over `M` into the matrices over `N`. -/
theorem stepHom_mem (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') {T : K →L[ℂ] K}
    (hT : T ∈ matrices v M) : stepHom v v' E b T ∈ matrices v' N :=
  mem_matrices_ofEntries hv' fun p q =>
    hE.map_mem (star_mul_mul_mem hb (entry_mem hv hT p.1 q.1) p.2 q.2)

/-- `Λ` is additive on the matrices over `M`. -/
theorem stepHom_add (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') {S T : K →L[ℂ] K}
    (hS : S ∈ matrices v M) (hT : T ∈ matrices v M) :
    stepHom v v' E b (S + T) = stepHom v v' E b S + stepHom v v' E b T := by
  refine ext_entry hv' fun p q => ?_
  rw [entry_add, entry_stepHom hv', entry_stepHom hv', entry_stepHom hv', entry_add, mul_add,
    add_mul, hE.map_add (star_mul_mul_mem hb (entry_mem hv hS _ _) _ _)
      (star_mul_mul_mem hb (entry_mem hv hT _ _) _ _)]

/-- `Λ` is homogeneous on the matrices over `M`. -/
theorem stepHom_smul (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') (c : ℂ) {T : K →L[ℂ] K}
    (hT : T ∈ matrices v M) :
    stepHom v v' E b (c • T) = c • stepHom v v' E b T := by
  refine ext_entry hv' fun p q => ?_
  rw [entry_smul, entry_stepHom hv', entry_stepHom hv', entry_smul, mul_smul_comm,
    smul_mul_assoc, hE.map_smul c (star_mul_mul_mem hb (entry_mem hv hT _ _) _ _)]

/-- `Λ` is multiplicative on the matrices over `M`. -/
theorem stepHom_mul (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') {S T : K →L[ℂ] K}
    (hS : S ∈ matrices v M) (hT : T ∈ matrices v M) :
    stepHom v v' E b (S * T) = stepHom v v' E b S * stepHom v v' E b T := by
  refine ext_entry hv' fun p q => ?_
  rw [entry_stepHom hv', entry_mul hv', entry_mul hv, Fintype.sum_prod_type, Finset.mul_sum,
    Finset.sum_mul, hE.map_sum _ fun k _ => mul_mem (mul_mem (star_mem (hb.mem _))
      (mul_mem (entry_mem hv hS _ _) (entry_mem hv hT _ _))) (hb.mem _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := hb.sum_map_mul_map hE
    (mul_mem (star_mem (hb.mem p.2)) (entry_mem hv hS p.1 k))
    (mul_mem (entry_mem hv hT k q.1) (hb.mem q.2))
  simp only [entry_stepHom hv']
  simp only [mul_assoc] at h ⊢
  exact h.symm

/-- `Λ` preserves adjoints on the matrices over `M`. -/
theorem stepHom_star (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') {T : K →L[ℂ] K}
    (hT : T ∈ matrices v M) :
    stepHom v v' E b (star T) = star (stepHom v v' E b T) := by
  refine ext_entry hv' fun p q => ?_
  rw [entry_star, entry_stepHom hv', entry_stepHom hv', entry_star,
    ← hE.map_star (star_mul_mul_mem hb (entry_mem hv hT _ _) _ _), star_mul, star_mul,
    star_star, mul_assoc]

/-- The entries of `Λ 1`. -/
theorem entry_stepHom_one (hE : IsExpectation N M E) (hv : IsIsometryFamily v)
    (hv' : IsIsometryFamily v') (p q : ι × κ) :
    entry v' p q (stepHom v v' E b 1) = if p.1 = q.1 then E (star (b p.2) * b q.2) else 0 := by
  rw [entry_stepHom hv', entry_one hv]
  split_ifs with h
  · rw [mul_one]
  · rw [mul_zero, zero_mul, hE.map_zero]

end StepHom

section StepExp

/-- The map `Φ` of the `(ι × κ) × (ι × κ)` matrices back to the `ι × ι` matrices attached to a
Pimsner–Popa basis `b` with `∑ j, b j * star (b j) = r`: the entry of `Φ Y` at `(i, i')` is
`r⁻¹ • ∑ j l, E (b j * Y (i, j) (i', l) * star (b l))`. It is a left inverse of `Λ` on the
matrices over `N`, and a bimodule map over them. -/
noncomputable def stepExp (v : ι → H →L[ℂ] K) (v' : ι × κ → H →L[ℂ] K')
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (b : κ → H →L[ℂ] H) (r : ℝ) (Y : K' →L[ℂ] K') :
    K →L[ℂ] K :=
  ofEntries v fun i i' =>
    (r : ℂ)⁻¹ • ∑ j, ∑ l, E (b j * entry v' (i, j) (i', l) Y * star (b l))

omit [DecidableEq κ] in
/-- The entries of `Φ Y`. -/
theorem entry_stepExp (hv : IsIsometryFamily v) (Y : K' →L[ℂ] K') (i i' : ι) :
    entry v i i' (stepExp v v' E b r Y) =
      (r : ℂ)⁻¹ • ∑ j, ∑ l, E (b j * entry v' (i, j) (i', l) Y * star (b l)) :=
  entry_ofEntries hv _ i i'

omit [DecidableEq κ] in
/-- The products `b j * x * star (b l)` lie in `M`. -/
theorem mul_mul_star_mem (hb : IsQuasiBasis M E b) {x : H →L[ℂ] H} (hx : x ∈ M) (j l : κ) :
    b j * x * star (b l) ∈ M :=
  mul_mem (mul_mem (hb.mem j) hx) (star_mem (hb.mem l))

/-- `Φ` maps the matrices over `M` into the matrices over `N`. -/
theorem stepExp_mem (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') {Y : K' →L[ℂ] K'}
    (hY : Y ∈ matrices v' M) : stepExp v v' E b r Y ∈ matrices v N :=
  mem_matrices_ofEntries hv fun _ _ => smul_mem_vonNeumann N _ <| sum_mem fun j _ =>
    sum_mem fun l _ => hE.map_mem (mul_mul_star_mem hb (entry_mem hv' hY _ _) j l)

/-- Entries of the product of a block-diagonal operator matrix, with the same block `a` in every
diagonal position of the first index, and an operator. -/
theorem entry_ofEntries_diag_mul (hv' : IsIsometryFamily v') (a : κ → κ → H →L[ℂ] H)
    (T : K' →L[ℂ] K') (i : ι) (j : κ) (q : ι × κ) :
    entry v' (i, j) q (ofEntries v' (fun p q => if p.1 = q.1 then a p.2 q.2 else 0) * T) =
      ∑ m, a j m * entry v' (i, m) q T := by
  rw [entry_mul hv', Fintype.sum_prod_type]
  simp only [entry_ofEntries hv']
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [Ne.symm hi']
  · simp

/-- Entries of the product of an operator and a block-diagonal operator matrix. -/
theorem entry_mul_ofEntries_diag (hv' : IsIsometryFamily v') (a : κ → κ → H →L[ℂ] H)
    (T : K' →L[ℂ] K') (p : ι × κ) (i : ι) (l : κ) :
    entry v' p (i, l) (T * ofEntries v' (fun p q => if p.1 = q.1 then a p.2 q.2 else 0)) =
      ∑ m, entry v' p (i, m) T * a m l := by
  rw [entry_mul hv', Fintype.sum_prod_type]
  simp only [entry_ofEntries hv']
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi']
  · simp

/-- **The quasi-basis of the step.** The corner of the matrices over `N` under the projection
`Λ 1` has a finite quasi-basis for `Λ ∘ Φ`: there are operators `u x`, `u' x`, indexed by pairs
of basis indices, with `u' x` in the corner, such that `Y = ∑ x, u x * Λ (Φ (u' x * Y))` for
every `Y` in the corner. For `x = (j, l)` they are the matrices with the diagonal blocks
`E (star (b j') * b j) * E (b l * b l')` and
`r • E (star (b j') * star (b l)) * E (star (b j) * b l')` at `(j', l')`. -/
theorem exists_quasiBasis_stepExp (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') (hr : r ≠ 0) :
    ∃ u u' : κ × κ → K' →L[ℂ] K',
      (∀ x, u' x ∈ matrices v' N ∧
        stepHom v v' E b 1 * u' x * stepHom v v' E b 1 = u' x) ∧
      ∀ Y ∈ matrices v' N, stepHom v v' E b 1 * Y * stepHom v v' E b 1 = Y →
        Y = ∑ x, u x * stepHom v v' E b (stepExp v v' E b r (u' x * Y)) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have hLam : ∀ (T : K →L[ℂ] K) (p q : ι × κ), entry v' p q (stepHom v v' E b T) =
      E (star (b p.2) * entry v p.1 q.1 T * b q.2) := fun T p q => entry_stepHom hv' T p q
  have hPhi : ∀ (Z : K' →L[ℂ] K') (i i' : ι), entry v i i' (stepExp v v' E b r Z) =
      (r : ℂ)⁻¹ • ∑ j, ∑ l, E (b j * entry v' (i, j) (i', l) Z * star (b l)) :=
    fun Z i i' => entry_stepExp hv Z i i'
  have hbM : ∀ j, b j ∈ M := hb.mem
  have hbsM : ∀ j, star (b j) ∈ M := fun j => star_mem (hbM j)
  have hNM : N ≤ M := hE.le
  have hP : stepHom v v' E b 1 =
      ofEntries v' (fun p q => if p.1 = q.1 then E (star (b p.2) * b q.2) else 0) := by
    refine ext_entry hv' fun p q => ?_
    rw [hLam 1 p q, entry_ofEntries hv', entry_one hv]
    split_ifs with h
    · rw [mul_one]
    · rw [mul_zero, zero_mul, hE.map_zero]
  have hcon := fun (a x : H →L[ℂ] H) (ha : a ∈ M) (hx : x ∈ M) => hb.sum_map_mul_map hE ha hx
  obtain ⟨U, hU⟩ : ∃ U : κ × κ → K' →L[ℂ] K', ∀ x, U x = ofEntries v' (fun p q =>
      if p.1 = q.1 then E (star (b p.2) * b x.1) * E (b x.2 * b q.2) else 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U' : κ × κ → K' →L[ℂ] K', ∀ x, U' x = ofEntries v' (fun p q =>
      if p.1 = q.1 then E (star (b p.2) * star (b x.2)) * E (star (b x.1) * b q.2) else 0) :=
    ⟨_, fun _ => rfl⟩
  have hU'mem : ∀ x, U' x ∈ matrices v' N := fun x => by
    rw [hU' x]
    refine mem_matrices_ofEntries hv' (fun p q => ?_)
    split_ifs
    · exact mul_mem (hE.map_mem (mul_mem (hbsM _) (hbsM _)))
        (hE.map_mem (mul_mem (hbsM _) (hbM _)))
    · exact zero_mem N
  refine ⟨U, fun x => (r : ℂ) • U' x, fun x => ⟨(matrices v' N).smul_mem _ (hU'mem x), ?_⟩,
    fun Y hY hYP => ?_⟩
  · show stepHom v v' E b 1 * ((r : ℂ) • U' x) * stepHom v v' E b 1 = (r : ℂ) • U' x
    rw [hP]
    refine ext_entry hv' ?_
    rintro ⟨i, j'⟩ ⟨i', l'⟩
    rw [entry_mul_ofEntries_diag hv' (fun j l => E (star (b j) * b l))]
    simp only [entry_ofEntries_diag_mul hv' (fun j l => E (star (b j) * b l)), entry_smul, hU' x,
      entry_ofEntries hv']
    by_cases hii : i = i'
    · simp only [hii, if_true]
      rw [← hcon _ _ (hbsM j') (hbsM x.2), ← hcon _ _ (hbsM x.1) (hbM l'), Finset.sum_mul_sum,
        Finset.smul_sum]
      simp only [Finset.sum_mul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => ?_
      simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    · simp [hii]
  · show Y = ∑ x, U x * stepHom v v' E b (stepExp v v' E b r ((r : ℂ) • U' x * Y))
    refine ext_entry hv' ?_
    rintro ⟨i, j'⟩ ⟨i', l'⟩
    have hy : ∀ p q, entry v' p q Y ∈ N := (mem_matrices_iff hv').mp hY
    have hZ : ∀ x, (r : ℂ) • U' x * Y ∈ matrices v' N := fun x =>
      mul_mem ((matrices v' N).smul_mem _ (hU'mem x)) hY
    have hPhiN : ∀ x, stepExp v v' E b r ((r : ℂ) • U' x * Y) ∈ matrices v N := by
      intro x
      rw [mem_matrices_iff hv]
      intro i i'
      rw [hPhi]
      exact N.smul_mem _ (sum_mem fun j _ => sum_mem fun l _ => hE.map_mem
        (mul_mem (mul_mem (hbM j) (hNM ((mem_matrices_iff hv').mp (hZ x) _ _))) (hbsM l)))
    obtain ⟨g, hg⟩ : ∃ g : κ → κ → H →L[ℂ] H, ∀ j l'', g j l'' =
        ∑ m, E (star (b j) * b m) * entry v' (i, m) (i', l'') Y := ⟨_, fun _ _ => rfl⟩
    have hgN : ∀ j l'', g j l'' ∈ N := fun j l'' => by
      rw [hg]
      exact sum_mem fun m _ => mul_mem (hE.map_mem (mul_mem (hbsM j) (hbM m))) (hy _ _)
    -- the entries of `Φ (u' x * Y)`
    have hW : ∀ x : κ × κ, entry v i i' (stepExp v v' E b r ((r : ℂ) • U' x * Y)) =
        ∑ l'', E (star (b x.2) * g x.1 l'' * star (b l'')) := by
      intro x
      rw [hPhi]
      have h1 : ∀ j'' l'', entry v' (i, j'') (i', l'') ((r : ℂ) • U' x * Y) =
          (r : ℂ) • (E (star (b j'') * star (b x.2)) * g x.1 l'') := by
        intro j'' l''
        rw [smul_mul_assoc, entry_smul, hU' x, entry_ofEntries_diag_mul hv'
          (fun j l => E (star (b j) * star (b x.2)) * E (star (b x.1) * b l)), hg]
        simp only [mul_assoc, Finset.mul_sum]
      simp_rw [h1]
      have h2 : ∀ j'' l'', E (b j'' * ((r : ℂ) • (E (star (b j'') * star (b x.2)) * g x.1 l'')) *
          star (b l'')) = (r : ℂ) • E (b j'' * E (star (b j'') * star (b x.2)) * g x.1 l'' *
            star (b l'')) := by
        intro j'' l''
        rw [mul_smul_comm, smul_mul_assoc, hE.map_smul, ← mul_assoc (b j'')]
        exact mul_mem (mul_mem (hbM j'') (mul_mem (hE.map_mem' (mul_mem (hbsM j'') (hbsM x.2)))
          (hNM (hgN _ _)))) (hbsM l'')
      simp_rw [h2]
      rw [Finset.sum_comm]
      simp_rw [← Finset.smul_sum]
      rw [smul_smul, inv_mul_cancel₀ hr', one_smul]
      refine Finset.sum_congr rfl fun l'' _ => ?_
      rw [← hE.map_sum _ (fun j'' _ => mul_mem (mul_mem (mul_mem (hbM j'')
        (hE.map_mem' (mul_mem (hbsM j'') (hbsM x.2)))) (hNM (hgN _ _))) (hbsM l'')),
        ← Finset.sum_mul, ← Finset.sum_mul, hb.expansion (hbsM x.2)]
    -- the entries of `u x * Λ S`
    have hB : ∀ x : κ × κ, ∀ S ∈ matrices v N,
        entry v' (i, j') (i', l') (U x * stepHom v v' E b S) =
          E (star (b j') * b x.1) * E (b x.2 * (entry v i i' S * b l')) := by
      intro x S hS
      rw [hU x, entry_ofEntries_diag_mul hv'
        (fun j l => E (star (b j) * b x.1) * E (b x.2 * b l))]
      simp_rw [hLam S, mul_assoc]
      rw [← Finset.mul_sum, hcon _ _ (hbM x.2)
        (mul_mem (hNM ((mem_matrices_iff hv).mp hS i i')) (hbM l'))]
    -- summation over the second index of the quasi-basis
    have h4 : ∀ j, ∑ l, E (b l * ((∑ l'', E (star (b l) * g j l'' * star (b l''))) * b l')) =
        ∑ l'', g j l'' * E (star (b l'') * b l') := by
      intro j
      have h41 : ∀ l, E (b l * ((∑ l'', E (star (b l) * g j l'' * star (b l''))) * b l')) =
          ∑ l'', E (b l * E (star (b l) * (g j l'' * star (b l''))) * b l') := by
        intro l
        rw [Finset.sum_mul, Finset.mul_sum, hE.map_sum _ (fun l'' _ => mul_mem (hbM l)
          (mul_mem (hE.map_mem' (mul_mem (mul_mem (hbsM l) (hNM (hgN _ _))) (hbsM l'')))
            (hbM l')))]
        refine Finset.sum_congr rfl fun l'' _ => ?_
        rw [mul_assoc (star (b l)), mul_assoc (b l)]
      simp_rw [h41]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l'' _ => ?_
      have hX : g j l'' * star (b l'') ∈ M := mul_mem (hNM (hgN _ _)) (hbsM l'')
      rw [← hE.map_sum _ (fun l _ => mul_mem (mul_mem (hbM l)
        (hE.map_mem' (mul_mem (hbsM l) hX))) (hbM l')), ← Finset.sum_mul, hb.expansion hX,
        mul_assoc, hE.map_mul_left (hgN j l'') (mul_mem (hbsM l'') (hbM l'))]
    -- summation over the first index of the quasi-basis
    have h5 : ∀ l'', ∑ j, E (star (b j') * b j) * g j l'' =
        ∑ m, E (star (b j') * b m) * entry v' (i, m) (i', l'') Y := by
      intro l''
      simp only [hg, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_mul, hcon _ _ (hbsM j') (hbM m)]
    -- the corner condition on `Y`
    have h6 : entry v' (i, j') (i', l') Y = ∑ l'', (∑ m, E (star (b j') * b m) *
        entry v' (i, m) (i', l'') Y) * E (star (b l'') * b l') := by
      conv_lhs => rw [← hYP, hP]
      rw [entry_mul_ofEntries_diag hv' (fun j l => E (star (b j) * b l))]
      simp_rw [entry_ofEntries_diag_mul hv' (fun j l => E (star (b j) * b l))]
    rw [h6, entry_sum]
    simp_rw [hB _ _ (hPhiN _), hW]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, h4, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l'' _ => ?_
    rw [← h5 l'', Finset.sum_mul]
    simp_rw [mul_assoc]

/-- `Φ` is additive on the matrices over `M`. -/
theorem stepExp_add (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') {Y Z : K' →L[ℂ] K'}
    (hY : Y ∈ matrices v' M) (hZ : Z ∈ matrices v' M) :
    stepExp v v' E b r (Y + Z) = stepExp v v' E b r Y + stepExp v v' E b r Z := by
  refine ext_entry hv fun i i' => ?_
  have key : ∀ j l, E (b j * entry v' (i, j) (i', l) (Y + Z) * star (b l)) =
      E (b j * entry v' (i, j) (i', l) Y * star (b l)) +
        E (b j * entry v' (i, j) (i', l) Z * star (b l)) := fun j l => by
    rw [entry_add, mul_add, add_mul, hE.map_add (mul_mul_star_mem hb (entry_mem hv' hY _ _) j l)
      (mul_mul_star_mem hb (entry_mem hv' hZ _ _) j l)]
  rw [entry_add, entry_stepExp hv, entry_stepExp hv, entry_stepExp hv]
  simp only [key, Finset.sum_add_distrib, smul_add]

/-- `Φ` is homogeneous on the matrices over `M`. -/
theorem stepExp_smul (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') (c : ℂ) {Y : K' →L[ℂ] K'}
    (hY : Y ∈ matrices v' M) :
    stepExp v v' E b r (c • Y) = c • stepExp v v' E b r Y := by
  refine ext_entry hv fun i i' => ?_
  have key : ∀ j l, E (b j * entry v' (i, j) (i', l) (c • Y) * star (b l)) =
      c • E (b j * entry v' (i, j) (i', l) Y * star (b l)) := fun j l => by
    rw [entry_smul, mul_smul_comm, smul_mul_assoc,
      hE.map_smul c (mul_mul_star_mem hb (entry_mem hv' hY _ _) j l)]
  rw [entry_smul, entry_stepExp hv, entry_stepExp hv]
  simp only [key, ← Finset.smul_sum]
  rw [smul_comm]

/-- `Φ (Λ S * Y) = S * Φ Y` for a matrix `S` over `N` and a matrix `Y` over `M`. -/
theorem stepExp_stepHom_mul (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') {S : K →L[ℂ] K}
    (hS : S ∈ matrices v N) {Y : K' →L[ℂ] K'} (hY : Y ∈ matrices v' M) :
    stepExp v v' E b r (stepHom v v' E b S * Y) = S * stepExp v v' E b r Y := by
  have hSM : S ∈ matrices v M := matrices_mono hv hE.le hS
  refine ext_entry hv fun i i' => ?_
  rw [entry_stepExp hv, entry_mul hv]
  simp only [entry_stepExp hv, mul_smul_comm, ← Finset.smul_sum]
  congr 1
  -- for each `l`, contract the sum over `j`
  have key : ∀ l, ∑ j, E (b j * entry v' (i, j) (i', l) (stepHom v v' E b S * Y) * star (b l)) =
      ∑ k, ∑ m, entry v i k S * E (b m * entry v' (k, m) (i', l) Y * star (b l)) := by
    intro l
    have h1 : ∀ j, E (b j * entry v' (i, j) (i', l) (stepHom v v' E b S * Y) * star (b l)) =
        ∑ k, ∑ m, E (b j * E (star (b j) * (entry v i k S * b m)) *
          (entry v' (k, m) (i', l) Y * star (b l))) := by
      intro j
      rw [entry_mul hv', Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul,
        hE.map_sum _ fun k _ => ?_]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, hE.map_sum _ fun m _ => ?_]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [entry_stepHom hv']
          simp only [mul_assoc]
        · exact mul_mem (mul_mem (hb.mem j) (mul_mem
            (hE.le (entry_mem hv' (stepHom_mem hE hb hv hv' hSM) _ _))
            (entry_mem hv' hY _ _))) (star_mem (hb.mem l))
      · exact mul_mem (mul_mem (hb.mem j) (sum_mem fun m _ => mul_mem
          (hE.le (entry_mem hv' (stepHom_mem hE hb hv hv' hSM) _ _))
          (entry_mem hv' hY _ _))) (star_mem (hb.mem l))
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hx : entry v i k S * b m ∈ M := mul_mem (hE.le (entry_mem hv hS i k)) (hb.mem m)
    have hz : entry v' (k, m) (i', l) Y * star (b l) ∈ M :=
      mul_mem (entry_mem hv' hY _ _) (star_mem (hb.mem l))
    rw [hb.sum_map_mul_map_mul hE hx hz, mul_assoc (entry v i k S),
      hE.map_mul_left (entry_mem hv hS i k) (mul_mem (hb.mem m) hz), mul_assoc (b m)]
  rw [Finset.sum_comm]
  simp only [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]

/-- `Φ (Y * Λ S) = Φ Y * S` for a matrix `S` over `N` and a matrix `Y` over `M`. -/
theorem stepExp_mul_stepHom (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') {S : K →L[ℂ] K}
    (hS : S ∈ matrices v N) {Y : K' →L[ℂ] K'} (hY : Y ∈ matrices v' M) :
    stepExp v v' E b r (Y * stepHom v v' E b S) = stepExp v v' E b r Y * S := by
  have hSM : S ∈ matrices v M := matrices_mono hv hE.le hS
  refine ext_entry hv fun i i' => ?_
  rw [entry_stepExp hv, entry_mul hv]
  simp only [entry_stepExp hv, smul_mul_assoc, ← Finset.smul_sum]
  congr 1
  -- for each `j`, contract the sum over `l`
  have key : ∀ j, ∑ l, E (b j * entry v' (i, j) (i', l) (Y * stepHom v v' E b S) * star (b l)) =
      ∑ k, ∑ m, E (b j * entry v' (i, j) (k, m) Y * star (b m)) * entry v k i' S := by
    intro j
    have h1 : ∀ l, E (b j * entry v' (i, j) (i', l) (Y * stepHom v v' E b S) * star (b l)) =
        ∑ k, ∑ m, E (b j * entry v' (i, j) (k, m) Y *
          E (star (b m) * entry v k i' S * b l) * star (b l)) := by
      intro l
      rw [entry_mul hv', Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul,
        hE.map_sum _ fun k _ => ?_]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, hE.map_sum _ fun m _ => ?_]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [entry_stepHom hv']
          simp only [mul_assoc]
        · exact mul_mem (mul_mem (hb.mem j) (mul_mem (entry_mem hv' hY _ _)
            (hE.le (entry_mem hv' (stepHom_mem hE hb hv hv' hSM) _ _)))) (star_mem (hb.mem l))
      · exact mul_mem (mul_mem (hb.mem j) (sum_mem fun m _ => mul_mem (entry_mem hv' hY _ _)
          (hE.le (entry_mem hv' (stepHom_mem hE hb hv hv' hSM) _ _)))) (star_mem (hb.mem l))
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hx : star (b m) * entry v k i' S ∈ M :=
      mul_mem (star_mem (hb.mem m)) (hE.le (entry_mem hv hS k i'))
    have hz : b j * entry v' (i, j) (k, m) Y ∈ M := mul_mem (hb.mem j) (entry_mem hv' hY _ _)
    rw [hb.sum_map_mul_map_mul_star hE hx hz, ← mul_assoc,
      hE.map_mul_right (mul_mem hz (star_mem (hb.mem m))) (entry_mem hv hS k i')]
  simp only [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

/-- `Φ 1 = 1` when `∑ j, b j * star (b j) = r` with `r ≠ 0`. -/
theorem stepExp_one (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v')
    (hbr : ∑ j, b j * star (b j) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr : r ≠ 0) :
    stepExp v v' E b r (1 : K' →L[ℂ] K') = 1 := by
  refine ext_entry hv fun i i' => ?_
  rw [entry_stepExp hv, entry_one hv]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  split_ifs with h
  · subst h
    have h1 : ∀ j, ∑ l, E (b j * entry v' (i, j) (i, l) (1 : K' →L[ℂ] K') * star (b l)) =
        E (b j * star (b j)) := by
      intro j
      rw [Finset.sum_eq_single j]
      · rw [entry_one hv', if_pos rfl, mul_one]
      · intro l _ hlj
        rw [entry_one hv', if_neg (fun h => hlj (Prod.mk.inj h).2.symm), mul_zero, zero_mul,
          hE.map_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    simp only [h1]
    rw [← hE.map_sum _ fun j _ => mul_mem (hb.mem j) (star_mem (hb.mem j)), hbr,
      hE.map_of_mem (smul_mem_vonNeumann N _ (one_mem N)), smul_smul, inv_mul_cancel₀ hr',
      one_smul]
  · have h1 : ∀ j l, E (b j * entry v' (i, j) (i', l) (1 : K' →L[ℂ] K') * star (b l)) = 0 := by
      intro j l
      rw [entry_one hv', if_neg (fun h' => h (Prod.mk.inj h').1), mul_zero, zero_mul,
        hE.map_zero]
    simp only [h1, Finset.sum_const_zero, smul_zero]

/-- `Φ (Λ S) = S` for a matrix `S` over `N`. -/
theorem stepExp_stepHom (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v')
    (hbr : ∑ j, b j * star (b j) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr : r ≠ 0) {S : K →L[ℂ] K}
    (hS : S ∈ matrices v N) : stepExp v v' E b r (stepHom v v' E b S) = S := by
  have h := stepExp_stepHom_mul (r := r) hE hb hv hv' hS (one_mem (matrices v' M))
  rwa [mul_one, stepExp_one hE hb hv hv' hbr hr, mul_one] at h

end StepExp

section Corner

/-- `Λ 1` is a projection: it is idempotent. -/
theorem stepHom_one_mul_self (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') :
    stepHom v v' E b 1 * stepHom v v' E b 1 = stepHom v v' E b 1 := by
  rw [← stepHom_mul hE hb hv hv' (one_mem _) (one_mem _), one_mul]

/-- The entries of `Y * Λ 1`. -/
theorem entry_mul_stepHom_one (hE : IsExpectation N M E) (hv : IsIsometryFamily v)
    (hv' : IsIsometryFamily v') (Y : K' →L[ℂ] K') (p q : ι × κ) :
    entry v' p q (Y * stepHom v v' E b 1) =
      ∑ l, entry v' p (q.1, l) Y * E (star (b l) * b q.2) := by
  rw [entry_mul hv', Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [entry_stepHom_one hE hv hv', if_pos rfl]
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [entry_stepHom_one hE hv hv', if_neg hk, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Corner

section Trace

variable {τ : (H →L[ℂ] H) → ℂ}

/-- The sum of the traces of the diagonal entries of `Λ T` is `r` times that of `T`, when
`∑ j, b j * star (b j) = r`. -/
theorem sum_trace_entry_stepHom (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v')
    (hbr : ∑ j, b j * star (b j) = (r : ℂ) • (1 : H →L[ℂ] H)) (hτ : M.IsTrace τ)
    (hτE : ∀ x ∈ M, τ (E x) = τ x) {T : K →L[ℂ] K} (hT : T ∈ matrices v M) :
    ∑ p, τ (entry v' p p (stepHom v v' E b T)) = (r : ℂ) * ∑ i, τ (entry v i i T) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hTi := entry_mem hv hT i i
  have h1 : ∀ j, τ (entry v' (i, j) (i, j) (stepHom v v' E b T)) =
      τ (entry v i i T * (b j * star (b j))) := by
    intro j
    rw [entry_stepHom hv', hτE _ (star_mul_mul_mem hb hTi j j), mul_assoc,
      hτ.mul_comm (star_mem (hb.mem j)) (mul_mem hTi (hb.mem j)), mul_assoc]
  simp only [h1]
  rw [← hτ.map_sum _ _ fun j _ => mul_mem hTi (mul_mem (hb.mem j) (star_mem (hb.mem j))),
    ← Finset.mul_sum, hbr, mul_smul_comm, mul_one, hτ.map_smul _ hTi]

/-- The sum of the traces of the diagonal entries of `Φ Y` is `r⁻¹` times that of `Y`, for a
matrix `Y` over `N` with `Y * Λ 1 = Y`. -/
theorem sum_trace_entry_stepExp (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') (hτ : M.IsTrace τ)
    (hτE : ∀ x ∈ M, τ (E x) = τ x) {Y : K' →L[ℂ] K'} (hY : Y ∈ matrices v' N)
    (hYP : Y * stepHom v v' E b 1 = Y) :
    ∑ i, τ (entry v i i (stepExp v v' E b r Y)) = (r : ℂ)⁻¹ * ∑ p, τ (entry v' p p Y) := by
  have hYM : Y ∈ matrices v' M := matrices_mono hv' hE.le hY
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmem : ∀ j l, E (b j * entry v' (i, j) (i, l) Y * star (b l)) ∈ M := fun j l =>
    hE.map_mem' (mul_mul_star_mem hb (entry_mem hv' hYM _ _) j l)
  rw [entry_stepExp hv, hτ.map_smul _ (sum_mem fun j _ => sum_mem fun l _ => hmem j l),
    hτ.map_sum _ _ fun j _ => sum_mem fun l _ => hmem j l]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ l, τ (E (b j * entry v' (i, j) (i, l) Y * star (b l))) =
      τ (entry v' (i, j) (i, l) Y * E (star (b l) * b j)) := by
    intro l
    have hy := entry_mem hv' hY (i, j) (i, l)
    have hyM := hE.le hy
    rw [hτE _ (mul_mul_star_mem hb hyM j l), mul_assoc,
      hτ.mul_comm (hb.mem j) (mul_mem hyM (star_mem (hb.mem l))), mul_assoc,
      ← hτE _ (mul_mem hyM (mul_mem (star_mem (hb.mem l)) (hb.mem j))),
      hE.map_mul_left hy (mul_mem (star_mem (hb.mem l)) (hb.mem j))]
  rw [hτ.map_sum _ _ fun l _ => hmem j l]
  simp only [h1]
  rw [← hτ.map_sum _ _ fun l _ => mul_mem (entry_mem hv' hYM _ _)
    (hE.map_mem' (mul_mem (star_mem (hb.mem l)) (hb.mem j))),
    ← entry_mul_stepHom_one hE hv hv' Y (i, j) (i, j), hYP]

omit [DecidableEq κ] in
/-- A Pimsner–Popa basis with `∑ j, b j * star (b j) = r`, `r ≠ 0`, of an algebra with a trace
is not empty. -/
theorem card_ne_zero_of_sum_mul_star (hbr : ∑ j, b j * star (b j) = (r : ℂ) • (1 : H →L[ℂ] H))
    (hr : r ≠ 0) (hτ : M.IsTrace τ) : (Fintype.card κ : ℂ) ≠ 0 := by
  intro h
  have hκ : IsEmpty κ := Fintype.card_eq_zero_iff.1 (by exact_mod_cast h)
  rw [Finset.sum_of_isEmpty] at hbr
  have h1 : (1 : H →L[ℂ] H) = 0 := by
    rcases smul_eq_zero.1 hbr.symm with h3 | h3
    · exact absurd h3 (Complex.ofReal_ne_zero.2 hr)
    · exact h3
  have h2 := hτ.map_one
  rw [h1, hτ.map_zero] at h2
  exact zero_ne_one h2

/-- **The trace of `Λ T`.** The normalised trace of the matrices indexed by `ι × κ` takes at
`Λ T` the value `r / card κ` times the normalised trace of `T`. -/
theorem trace_stepHom (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v')
    (hbr : ∑ j, b j * star (b j) = (r : ℂ) • (1 : H →L[ℂ] H)) (hτ : M.IsTrace τ)
    (hτE : ∀ x ∈ M, τ (E x) = τ x) {T : K →L[ℂ] K} (hT : T ∈ matrices v M) :
    (Fintype.card (ι × κ) : ℂ)⁻¹ * ∑ p, τ (entry v' p p (stepHom v v' E b T)) =
      ((r : ℂ) / (Fintype.card κ : ℂ)) *
        ((Fintype.card ι : ℂ)⁻¹ * ∑ i, τ (entry v i i T)) := by
  rw [sum_trace_entry_stepHom hb hv hv' hbr hτ hτE hT, Fintype.card_prod, Nat.cast_mul,
    mul_inv]
  ring

/-- **The trace of `Φ Y`.** The normalised trace of the matrices indexed by `ι` takes at `Φ Y`
the value `card κ / r` times the normalised trace of `Y`, for a matrix `Y` over `N` with
`Y * Λ 1 = Y`. -/
theorem trace_stepExp (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v')
    (hbr : ∑ j, b j * star (b j) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr : r ≠ 0) (hτ : M.IsTrace τ)
    (hτE : ∀ x ∈ M, τ (E x) = τ x) {Y : K' →L[ℂ] K'} (hY : Y ∈ matrices v' N)
    (hYP : Y * stepHom v v' E b 1 = Y) :
    (Fintype.card ι : ℂ)⁻¹ * ∑ i, τ (entry v i i (stepExp v v' E b r Y)) =
      ((Fintype.card κ : ℂ) / (r : ℂ)) *
        ((Fintype.card (ι × κ) : ℂ)⁻¹ * ∑ p, τ (entry v' p p Y)) := by
  have hκ := card_ne_zero_of_sum_mul_star hbr hr hτ
  rw [sum_trace_entry_stepExp hE hb hv hv' hτ hτE hY hYP, Fintype.card_prod, Nat.cast_mul,
    mul_inv]
  field_simp

/-- **`Λ ∘ Φ` preserves the trace on the corner.** For a matrix `Y` over `N` in the corner of
`Λ 1`, the normalised trace of `Λ (Φ Y)` is that of `Y`. -/
theorem trace_stepHom_stepExp (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v')
    (hbr : ∑ j, b j * star (b j) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr : r ≠ 0) (hτ : M.IsTrace τ)
    (hτE : ∀ x ∈ M, τ (E x) = τ x) {Y : K' →L[ℂ] K'} (hY : Y ∈ matrices v' N)
    (hYP : stepHom v v' E b 1 * Y * stepHom v v' E b 1 = Y) :
    (Fintype.card (ι × κ) : ℂ)⁻¹ *
        ∑ p, τ (entry v' p p (stepHom v v' E b (stepExp v v' E b r Y))) =
      (Fintype.card (ι × κ) : ℂ)⁻¹ * ∑ p, τ (entry v' p p Y) := by
  have hκ := card_ne_zero_of_sum_mul_star hbr hr hτ
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have hYP' : Y * stepHom v v' E b 1 = Y := by
    rw [← hYP, mul_assoc, stepHom_one_mul_self hE hb hv hv']
  have hΦ : stepExp v v' E b r Y ∈ matrices v M :=
    matrices_mono hv hE.le (stepExp_mem hE hb hv hv' (matrices_mono hv' hE.le hY))
  rw [trace_stepHom hb hv hv' hbr hτ hτE hΦ,
    trace_stepExp hE hb hv hv' hbr hr hτ hτE hY hYP', ← mul_assoc]
  have : (r : ℂ) / (Fintype.card κ : ℂ) * ((Fintype.card κ : ℂ) / (r : ℂ)) = 1 := by
    field_simp
  rw [this, one_mul]

end Trace

section FiniteIndexHom

/-- The map `θ` is a star-homomorphism of finite index of the von Neumann algebra `N` into the
matrices over `N`: on `N` it respects sums, scalars, products and adjoints, `θ 1` is a nonzero
projection `Q`, and the corner `Q R Q` of the matrices `R` over `N` has a map `F` into `θ N` that
is bimodular over `θ N`, preserves a trace `t` of `R` and satisfies the Pimsner–Popa inequality
`‖star y * y‖ ≤ C * ‖F (star y * y)‖`. These are the hypotheses of
`VonNeumannAlgebra.exists_simple_decomposition`; only the values of `θ` on `N` matter. -/
def IsFiniteIndexHom (N : VonNeumannAlgebra H) (v : ι → H →L[ℂ] K)
    (θ : (H →L[ℂ] H) → (K →L[ℂ] K)) : Prop :=
  θ 1 ≠ 0 ∧ (∀ a ∈ N, θ a ∈ matrices v N) ∧ (∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b) ∧
    (∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a) ∧ (∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b) ∧
    (∀ a ∈ N, θ (star a) = star (θ a)) ∧
    ∃ (t : (K →L[ℂ] K) → ℂ) (F : (K →L[ℂ] K) → (K →L[ℂ] K)) (C : ℝ),
      (matrices v N).IsTrace t ∧
      (∀ y ∈ matrices v N, θ 1 * y * θ 1 = y → ∃ a ∈ N, F y = θ a) ∧
      (∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ matrices v N, θ 1 * y * θ 1 = y →
        F (θ a * y * θ b) = θ a * F y * θ b) ∧
      (∀ y ∈ matrices v N, θ 1 * y * θ 1 = y → t (F y) = t y) ∧
      ∀ y ∈ matrices v N, θ 1 * y * θ 1 = y → ‖star y * y‖ ≤ C * ‖F (star y * y)‖

omit [DecidableEq ι] in
/-- **The simple decomposition for a star-homomorphism of finite index.** If `θ` is a
star-homomorphism of finite index of a factor `N` with a trace into the matrices over `N`, then
`θ 1` is a finite sum of pairwise orthogonal nonzero projections `p i` of the matrices that
commute with `θ N`, are minimal with this property, and are generated by each nonzero `z` with
`p i * z = z` as a finite sum `∑ θ (a l) * z * w l`. -/
theorem IsFiniteIndexHom.exists_simple_decomposition {θ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hθ : IsFiniteIndexHom N v θ) (hN : N.IsFactorB) {τ : (H →L[ℂ] H) → ℂ} (hτ : N.IsTrace τ) :
    ∃ (s : ℕ) (p : Fin s → K →L[ℂ] K),
      (∀ i, IsStarProjection (p i) ∧ p i ∈ matrices v N ∧ p i ≠ 0 ∧
        ∀ a ∈ N, p i * θ a = θ a * p i) ∧
      (∀ i j, i ≠ j → p i * p j = 0) ∧ ∑ i, p i = θ 1 ∧
      (∀ i, ∀ c ∈ matrices v N, (∀ a ∈ N, c * θ a = θ a * c) → ∃ z : ℂ, p i * c * p i = z • p i) ∧
      ∀ i, ∀ z ∈ matrices v N, p i * z = z → z ≠ 0 →
        ∃ (m : ℕ) (a : Fin m → H →L[ℂ] H) (w : Fin m → K →L[ℂ] K),
          (∀ l, a l ∈ N) ∧ (∀ l, w l ∈ matrices v N) ∧ ∑ l, θ (a l) * z * w l = p i := by
  obtain ⟨h1, hR, hadd, hsmul, hmul, hstar, t, F, C, ht, hF, hFbim, hFt, hFpp⟩ := hθ
  have hQQ : θ 1 * θ 1 = θ 1 := by rw [← hmul 1 (one_mem N) 1 (one_mem N), one_mul]
  have hQstar : star (θ 1) = θ 1 := by rw [← hstar 1 (one_mem N), star_one]
  exact VonNeumannAlgebra.exists_simple_decomposition N hN hτ (matrices v N) ht (θ 1)
    ⟨hQQ, hQstar⟩ (hR 1 (one_mem N)) h1 θ hR hadd hsmul hmul hstar rfl F hF hFbim hFt C hFpp

/-- **The step of the corner data.** Let `θ` map the factor `N` into the corner `Q R Q` of the
matrices `R` over `N`, with a map `F` of the corner into `θ N` that is bimodular over `θ N`,
preserves a trace `t` of `R` and satisfies the Pimsner–Popa inequality. Then `Λ ∘ θ` maps `N`
into the corner of the larger matrices under the nonzero projection `Λ Q`, and `Λ ∘ F ∘ Φ` has the
same properties there, for traces `t`, `t'` that `Λ` scales and `Λ ∘ Φ` preserves. -/
theorem exists_norm_star_mul_self_le_stepHom (hN : N.IsFactorB) (hE : IsExpectation N M E)
    (hb : IsQuasiBasis M E b) (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') [Nonempty ι]
    (hbr : ∑ j, b j * star (b j) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr : r ≠ 0)
    {t : (K →L[ℂ] K) → ℂ} (ht : (matrices v N).IsTrace t) {t' : (K' →L[ℂ] K') → ℂ}
    (ht' : (matrices v' N).IsTrace t') {c : ℂ}
    (hLt : ∀ S ∈ matrices v N, t' (stepHom v v' E b S) = c * t S)
    (hPt : ∀ Y ∈ matrices v' N, stepHom v v' E b 1 * Y * stepHom v v' E b 1 = Y →
      t' (stepHom v v' E b (stepExp v v' E b r Y)) = t' Y)
    {Q : K →L[ℂ] K} (hQ0 : Q ≠ 0) {θ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hθR : ∀ a ∈ N, θ a ∈ matrices v N) (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q)
    {F : (K →L[ℂ] K) → (K →L[ℂ] K)}
    (hF : ∀ y ∈ matrices v N, Q * y * Q = y → ∃ a ∈ N, F y = θ a)
    (hFbim : ∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ matrices v N, Q * y * Q = y →
      F (θ a * y * θ b) = θ a * F y * θ b)
    (hFt : ∀ y ∈ matrices v N, Q * y * Q = y → t (F y) = t y) {C : ℝ}
    (hFpp : ∀ y ∈ matrices v N, Q * y * Q = y → ‖star y * y‖ ≤ C * ‖F (star y * y)‖) :
    IsStarProjection (stepHom v v' E b Q) ∧ stepHom v v' E b Q ∈ matrices v' N ∧
      stepHom v v' E b Q ≠ 0 ∧ (∀ a ∈ N, stepHom v v' E b (θ a) ∈ matrices v' N) ∧
      (∀ a ∈ N, ∀ b' ∈ N,
        stepHom v v' E b (θ (a + b')) = stepHom v v' E b (θ a) + stepHom v v' E b (θ b')) ∧
      (∀ (c : ℂ), ∀ a ∈ N, stepHom v v' E b (θ (c • a)) = c • stepHom v v' E b (θ a)) ∧
      (∀ a ∈ N, ∀ b' ∈ N,
        stepHom v v' E b (θ (a * b')) = stepHom v v' E b (θ a) * stepHom v v' E b (θ b')) ∧
      (∀ a ∈ N, stepHom v v' E b (θ (star a)) = star (stepHom v v' E b (θ a))) ∧
      stepHom v v' E b (θ 1) = stepHom v v' E b Q ∧
      (∀ y ∈ matrices v' N, stepHom v v' E b Q * y * stepHom v v' E b Q = y →
        ∃ a ∈ N, stepHom v v' E b (F (stepExp v v' E b r y)) = stepHom v v' E b (θ a)) ∧
      (∀ a ∈ N, ∀ b' ∈ N, ∀ y ∈ matrices v' N,
        stepHom v v' E b Q * y * stepHom v v' E b Q = y →
        stepHom v v' E b (F (stepExp v v' E b r
          (stepHom v v' E b (θ a) * y * stepHom v v' E b (θ b')))) =
        stepHom v v' E b (θ a) * stepHom v v' E b (F (stepExp v v' E b r y)) *
          stepHom v v' E b (θ b')) ∧
      (∀ y ∈ matrices v' N, stepHom v v' E b Q * y * stepHom v v' E b Q = y →
        t' (stepHom v v' E b (F (stepExp v v' E b r y))) = t' y) ∧
      ∃ C' : ℝ, ∀ y ∈ matrices v' N, stepHom v v' E b Q * y * stepHom v v' E b Q = y →
        ‖star y * y‖ ≤ C' * ‖stepHom v v' E b (F (stepExp v v' E b r (star y * y)))‖ := by
  have hmono := matrices_mono hv hE.le
  have hmono' := matrices_mono hv' hE.le
  have hone : stepHom v v' E b 1 ≠ 0 := by
    intro h0
    have h1 := stepExp_stepHom (r := r) hE hb hv hv' hbr hr (one_mem (matrices v N))
    have h2 := stepExp_smul (r := r) hE hb hv hv' 0 (zero_mem (matrices v' M))
    rw [zero_smul, zero_smul] at h2
    rw [h0, h2] at h1
    apply hQ0
    rw [← mul_one Q, ← h1, mul_zero]
  obtain ⟨u, u', hu', hqb⟩ := exists_quasiBasis_stepExp (r := r) hE hb hv hv' hr
  exact VonNeumannAlgebra.exists_norm_star_mul_self_le_comp (isFactor_matrices hv hN) ht ht' hQ0
    hθR hθadd hθsmul hθmul hθstar hθone hF hFbim hFt hFpp
    (fun S hS => stepHom_mem hE hb hv hv' (hmono hS))
    (fun S hS T hT => stepHom_add hE hb hv hv' (hmono hS) (hmono hT))
    (fun c S hS => stepHom_smul hE hb hv hv' c (hmono hS))
    (fun S hS T hT => stepHom_mul hE hb hv hv' (hmono hS) (hmono hT))
    (fun S hS => stepHom_star hE hb hv hv' (hmono hS)) hone hLt
    (fun Y hY _ => stepExp_mem hE hb hv hv' (hmono' hY))
    (fun Y hY Z hZ _ _ => stepExp_add hE hb hv hv' (hmono' hY) (hmono' hZ))
    (fun c Y hY _ => stepExp_smul hE hb hv hv' c (hmono' hY))
    (fun S hS T hT Y hY _ => by
      rw [stepExp_mul_stepHom hE hb hv hv' hT
        (mul_mem (hmono' (stepHom_mem hE hb hv hv' (hmono hS))) (hmono' hY)),
        stepExp_stepHom_mul hE hb hv hv' hS (hmono' hY)])
    (fun S hS => stepExp_stepHom hE hb hv hv' hbr hr hS) hPt u u' hu' hqb

/-- **The base of the induction.** For a one-element index type the diagonal embedding, which
is then onto the matrices, is a star-homomorphism of finite index, with the identity as
expectation. -/
theorem isFiniteIndexHom_diag [Unique ι] (hv : IsIsometryFamily v) {τ : (H →L[ℂ] H) → ℂ}
    (hτ : N.IsTrace τ) : IsFiniteIndexHom N v (diag v) := by
  have ht := isTrace_matrices hv hτ
  have h1 : diag v (1 : H →L[ℂ] H) = 1 := diag_one hv
  have hne : (1 : K →L[ℂ] K) ≠ 0 := by
    intro h0
    have h2 := ht.map_one
    rw [h0, ht.map_zero] at h2
    exact zero_ne_one h2
  refine ⟨h1 ▸ hne, fun a ha => diag_mem_matrices hv ha, fun a _ c _ => diag_add hv a c,
    fun c a _ => diag_smul hv c a, fun a _ c _ => (diag_mul hv a c).symm,
    fun a _ => (star_diag a).symm, _, id, 1, ht, ?_, ?_, ?_, ?_⟩
  · intro y hy _
    refine ⟨entry v default default y, (mem_matrices_iff hv).mp hy _ _, ?_⟩
    refine ext_entry hv fun i j => ?_
    rw [entry_diag hv, Unique.eq_default i, Unique.eq_default j, if_pos rfl]
    rfl
  · intros
    rfl
  · intros
    rfl
  · intro y _ _
    rw [one_mul]
    rfl

/-- **The step of the induction.** If `θ` is a star-homomorphism of finite index of `N` into the
matrices over `N`, then so is `Λ ∘ θ`, for the step homomorphism `Λ` of a Pimsner–Popa basis of an
algebra `M` with a trace over the factor `N`, with `∑ j, b j * star (b j) = r`. -/
theorem IsFiniteIndexHom.stepHom {θ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hθ : IsFiniteIndexHom N v θ) (hN : N.IsFactorB) {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ)
    (hE : IsExpectation N M E) (hτE : ∀ x ∈ M, τ (E x) = τ x) (hb : IsQuasiBasis M E b)
    (hbr : ∑ j, b j * star (b j) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr : r ≠ 0)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v') [Nonempty ι] :
    IsFiniteIndexHom N v' (fun a => MatrixAmplification.stepHom v v' E b (θ a)) := by
  obtain ⟨h1, hR, hadd, hsmul, hmul, hstar, t, F, C, ht, hF, hFbim, hFt, hFpp⟩ := hθ
  have hτN : N.IsTrace τ := hτ.of_le hE.le
  have hκ : Nonempty κ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h0 =>
    card_ne_zero_of_sum_mul_star hbr hr hτ (by rw [h0, Nat.cast_zero]))
  have ht' := isTrace_matrices hv' hτN
  have hLt : ∀ S ∈ matrices v N, (Fintype.card (ι × κ) : ℂ)⁻¹ *
      ∑ p, τ (entry v' p p (MatrixAmplification.stepHom v v' E b S)) =
      ((r : ℂ) / (Fintype.card κ : ℂ)) * t S := by
    intro S hS
    rw [trace_stepHom hb hv hv' hbr hτ hτE (matrices_mono hv hE.le hS),
      trace_matrices_eq hv hN hτN ht hS]
  obtain ⟨-, -, hQ0, hθR', hθadd', hθsmul', hθmul', hθstar', -, hF', hFbim', hFt', C', hFpp'⟩ :=
    exists_norm_star_mul_self_le_stepHom hN hE hb hv hv' hbr hr ht ht' hLt
      (fun Y hY hYP => trace_stepHom_stepExp hE hb hv hv' hbr hr hτ hτE hY hYP) h1 hR hadd hsmul
      hmul hstar rfl hF hFbim hFt hFpp
  exact ⟨hQ0, hθR', hθadd', hθsmul', hθmul', hθstar', _, _, C', ht', hF', hFbim', hFt', hFpp'⟩

end FiniteIndexHom

end MatrixAmplification
