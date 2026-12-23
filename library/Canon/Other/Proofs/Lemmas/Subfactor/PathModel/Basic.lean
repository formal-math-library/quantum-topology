import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Tactic.IntervalCases

/-!
# The path model of the Jones projections

Fix `δ > 0` and let `μ j` be the numbers with `μ 0 = 1`, `μ 1 = δ`, `μ (j+2) = δ μ (j+1) - μ j`.
The algebras of the model are the endpoint-preserving matrices on walks from `0` on the vertices
up to the first zero of `μ`; the `k`-th Jones projection reflects the middle step of a walk
through the steps `k`, `k + 1`, and the Markov functional gives a walk ending at `j` the weight
`μ j / δ ^ n`.

## Main results

* `Canon.PathModel.proj_mul_proj`, `Canon.PathModel.star_proj`: they are projections.
* `Canon.PathModel.proj_succ_up_proj_succ`, `Canon.PathModel.up_proj_succ_up`: the two
  Temperley–Lieb relations.
* `Canon.PathModel.state_up_mul_proj`: the Markov property.
-/

open Matrix

namespace Canon.PathModel

/-- The weights of the vertices: `μ 0 = 1`, `μ 1 = δ`, `μ (j+2) = δ μ (j+1) - μ j`. -/
def weight (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => δ
  | j + 2 => δ * weight δ (j + 1) - weight δ j

/-- The weights stay nonnegative until they vanish. -/
structure IsAdmissible (δ : ℝ) : Prop where
  pos : 0 < δ
  nonneg : ∀ j, (∀ i ≤ j, 0 < weight δ i) → 0 ≤ weight δ (j + 1)

/-- The vertices of the graph: all weights up to the vertex are positive. -/
abbrev Vertex (δ : ℝ) : Type := {j : ℕ // ∀ i ≤ j, 0 < weight δ i}

variable {δ : ℝ}

/-- The weight of a vertex. -/
abbrev Vertex.weight (j : Vertex δ) : ℝ := PathModel.weight δ j.1

theorem Vertex.weight_pos (j : Vertex δ) : 0 < j.weight := j.2 _ le_rfl

/-- The neighbours of a vertex. -/
abbrev Step (j : Vertex δ) : Type := {i : Vertex δ // i.1 + 1 = j.1 ∨ j.1 + 1 = i.1}

instance (j : Vertex δ) : Finite (Step j) :=
  Finite.of_injective (fun i : Step j => (⟨i.1.1, by omega⟩ : Fin (j.1 + 2))) fun a b h =>
    Subtype.ext (Subtype.ext (congrArg Fin.val h))

noncomputable instance (j : Vertex δ) : Fintype (Step j) := Fintype.ofFinite _

theorem sum_step_weight (hδ : IsAdmissible δ) (j : Vertex δ) :
    ∑ i : Step j, i.1.weight = δ * j.weight := by
  classical
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    have h1 : ∀ i ≤ 1, 0 < weight δ i := fun i hi => by
      interval_cases i <;> simp [weight, hδ.pos]
    have hu : (Finset.univ : Finset (Step (⟨0, hj⟩ : Vertex δ))) =
        {⟨⟨1, h1⟩, Or.inr rfl⟩} := by
      ext ⟨⟨i, hi⟩, ha⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      rcases ha with ha | ha
      · exact absurd ha (by simp)
      · exact Subtype.ext (Subtype.ext ha.symm)
    rw [hu, Finset.sum_singleton]
    simp [Vertex.weight, weight]
  | succ j =>
    have hl : ∀ i ≤ j, 0 < weight δ i := fun i hi => hj i (hi.trans (Nat.le_succ j))
    by_cases hu : 0 < weight δ (j + 2)
    · have hr : ∀ i ≤ j + 2, 0 < weight δ i := fun i hi => by
        rcases hi.eq_or_lt with rfl | hlt
        · exact hu
        · exact hj i (by omega)
      have he : (Finset.univ : Finset (Step (⟨j + 1, hj⟩ : Vertex δ))) =
          {⟨⟨j, hl⟩, Or.inl rfl⟩, ⟨⟨j + 2, hr⟩, Or.inr rfl⟩} := by
        ext ⟨⟨i, hi⟩, ha⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases ha with ha | ha
        · exact Or.inl (Subtype.ext (Subtype.ext (Nat.succ.inj ha)))
        · exact Or.inr (Subtype.ext (Subtype.ext ha.symm))
      rw [he, Finset.sum_pair (by simp)]
      simp [Vertex.weight, weight]
    · have hz : weight δ (j + 2) = 0 := le_antisymm (not_lt.1 hu) (hδ.nonneg (j + 1) hj)
      have he : (Finset.univ : Finset (Step (⟨j + 1, hj⟩ : Vertex δ))) =
          {⟨⟨j, hl⟩, Or.inl rfl⟩} := by
        ext ⟨⟨i, hi⟩, ha⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        rcases ha with ha | ha
        · exact Subtype.ext (Subtype.ext (Nat.succ.inj ha))
        · exact absurd (hi (j + 2) (le_of_eq ha)) hu
      rw [he, Finset.sum_singleton]
      simp only [weight] at hz
      simp only [Vertex.weight]
      linarith

/-- The walks of length `n` from `0` to a vertex, by their last step. -/
abbrev Walk : ℕ → Vertex δ → Type
  | 0, j => {_x : Unit // j.1 = 0}
  | n + 1, j => Σ i : Step j, Walk n i.1

noncomputable instance Walk.fintype : ∀ (n : ℕ) (j : Vertex δ), Fintype (Walk n j)
  | 0, j => inferInstanceAs (Fintype {_x : Unit // j.1 = 0})
  | n + 1, j =>
    @Sigma.instFintype (Step j) (fun i => Walk n i.1) (fun i => Walk.fintype n i.1) _

instance Walk.decidableEq : ∀ (n : ℕ) (j : Vertex δ), DecidableEq (Walk n j)
  | 0, j => inferInstanceAs (DecidableEq {_x : Unit // j.1 = 0})
  | n + 1, j =>
    @Sigma.instDecidableEqSigma (Step j) (fun i => Walk n i.1) _ fun i => Walk.decidableEq n i.1

/-- The walk with its last step forgotten, with its end point. -/
def Walk.tail {n : ℕ} {j : Vertex δ} (u : Walk (n + 1) j) : Σ i : Vertex δ, Walk n i :=
  ⟨u.1.1, u.2⟩

theorem Walk.tail_injective {n : ℕ} {j : Vertex δ} :
    Function.Injective (Walk.tail (n := n) (j := j)) := by
  rintro ⟨⟨i, hi⟩, w⟩ ⟨⟨i', hi'⟩, w'⟩ h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
  exact congrArg (Sigma.mk _) (eq_of_heq h2)

/-- Endpoint-preserving matrices on the walks of length `n`. -/
abbrev Level (δ : ℝ) (n : ℕ) : Type := ∀ j : Vertex δ, Matrix (Walk n j) (Walk n j) ℂ

/-- A family of matrices between walks, acting on the initial parts of walks one step longer. -/
noncomputable def up {m n : ℕ} (X : ∀ j : Vertex δ, Matrix (Walk m j) (Walk n j) ℂ)
    (j : Vertex δ) : Matrix (Walk (m + 1) j) (Walk (n + 1) j) ℂ :=
  Matrix.blockDiagonal' fun i : Step j => X i.1

theorem up_mul {l m n : ℕ} (X : ∀ j : Vertex δ, Matrix (Walk l j) (Walk m j) ℂ)
    (Y : ∀ j : Vertex δ, Matrix (Walk m j) (Walk n j) ℂ) (j : Vertex δ) :
    up X j * up Y j = up (fun i => X i * Y i) j :=
  (Matrix.blockDiagonal'_mul (fun i : Step j => X i.1) fun i : Step j => Y i.1).symm

theorem up_conjTranspose {m n : ℕ} (X : ∀ j : Vertex δ, Matrix (Walk m j) (Walk n j) ℂ)
    (j : Vertex δ) : (up X j)ᴴ = up (fun i => (X i)ᴴ) j :=
  Matrix.blockDiagonal'_conjTranspose fun i : Step j => X i.1

theorem up_apply_same {m n : ℕ} (X : ∀ j : Vertex δ, Matrix (Walk m j) (Walk n j) ℂ)
    {j : Vertex δ} (i : Step j) (u : Walk m i.1) (v : Walk n i.1) :
    up X j ⟨i, u⟩ ⟨i, v⟩ = X i.1 u v :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _

theorem up_apply_ne {m n : ℕ} (X : ∀ j : Vertex δ, Matrix (Walk m j) (Walk n j) ℂ)
    {j : Vertex δ} {i i' : Step j} (h : i ≠ i') (u : Walk m i.1) (v : Walk n i'.1) :
    up X j ⟨i, u⟩ ⟨i', v⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne _ _ _ h

theorem up_one (n : ℕ) (j : Vertex δ) :
    up (fun i => (1 : Matrix (Walk n i) (Walk n i) ℂ)) j = 1 := by
  ext ⟨i, u⟩ ⟨i', v⟩
  by_cases h : i = i'
  · subst h
    by_cases h2 : u = v
    · subst h2; simp [up_apply_same]
    · rw [up_apply_same, Matrix.one_apply_ne h2, Matrix.one_apply_ne]
      exact fun hh => h2 (eq_of_heq (Sigma.mk.inj_iff.1 hh).2)
  · rw [up_apply_ne _ h, Matrix.one_apply_ne fun hh => h (congrArg Sigma.fst hh)]

theorem up_smul {m n : ℕ} (c : ℂ) (X : ∀ j : Vertex δ, Matrix (Walk m j) (Walk n j) ℂ)
    (j : Vertex δ) : up (fun i => c • X i) j = c • up X j :=
  Matrix.blockDiagonal'_smul c fun i : Step j => X i.1

/-- The isometry onto the range of a Jones projection: a walk to `j` is continued by an excursion
of two steps through a neighbour `i`, with amplitude `√(μ i / (δ μ j))`. -/
noncomputable def excursion (k : ℕ) (j : Vertex δ) : Matrix (Walk (k + 2) j) (Walk k j) ℂ :=
  open scoped Classical in
  Matrix.of fun u w => if Walk.tail u.2 = ⟨j, w⟩ then
    ((Real.sqrt (u.1.1.weight / (δ * j.weight)) : ℝ) : ℂ) else 0

/-- The excursion through a given neighbour. -/
def back {k : ℕ} {j : Vertex δ} (i : Step j) (w : Walk k j) : Walk (k + 2) j :=
  ⟨i, ⟨⟨j, i.2.symm⟩, w⟩⟩

theorem excursion_back {k : ℕ} {j : Vertex δ} (i : Step j) (w : Walk k j) :
    excursion k j (back i w) w = ((Real.sqrt (i.1.weight / (δ * j.weight)) : ℝ) : ℂ) := by
  classical
  exact if_pos rfl

theorem excursion_eq_zero {k : ℕ} {j : Vertex δ} {u : Walk (k + 2) j} {w : Walk k j}
    (h : ∀ i, u ≠ back i w) : excursion k j u w = 0 := by
  simp only [excursion, Matrix.of_apply, ite_eq_right_iff]
  intro ht
  refine absurd ?_ (h u.1)
  exact congrArg (Sigma.mk u.1) (Walk.tail_injective (ht.trans rfl))

theorem sum_excursion_mul {k : ℕ} {j : Vertex δ} (f : Walk (k + 2) j → ℂ) (w : Walk k j) :
    ∑ u, excursion k j u w * f u =
      ∑ i : Step j, ((Real.sqrt (i.1.weight / (δ * j.weight)) : ℝ) : ℂ) * f (back i w) := by
  classical
  have hinj : Function.Injective fun i : Step j => back i w := fun _ _ h => congrArg Sigma.fst h
  refine (Fintype.sum_of_injective _ hinj _ _ (fun u hu => ?_) fun i => ?_).symm
  · rw [excursion_eq_zero fun i hi => hu ⟨i, hi.symm⟩, zero_mul]
  · rw [excursion_back]

theorem star_excursion_apply {k : ℕ} {j : Vertex δ} (u : Walk (k + 2) j) (w : Walk k j) :
    star (excursion k j u w) = excursion k j u w := by
  simp only [excursion, Matrix.of_apply]
  split <;> simp

theorem conjTranspose_excursion_mul {k : ℕ} {j : Vertex δ} {α : Type*}
    (B : Matrix (Walk (k + 2) j) α ℂ) (w : Walk k j) (a : α) :
    ((excursion k j)ᴴ * B) w a =
      ∑ i : Step j, ((Real.sqrt (i.1.weight / (δ * j.weight)) : ℝ) : ℂ) * B (back i w) a := by
  rw [Matrix.mul_apply, ← sum_excursion_mul (fun u => B u a) w]
  simp [star_excursion_apply]

theorem excursion_isometry (hδ : IsAdmissible δ) (k : ℕ) (j : Vertex δ) :
    (excursion k j)ᴴ * excursion k j = 1 := by
  ext w w'
  rw [conjTranspose_excursion_mul]
  by_cases h : w = w'
  · subst h
    simp only [excursion_back, Matrix.one_apply_eq, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    have hsq : ∀ i : Step j, Real.sqrt (i.1.weight / (δ * j.weight)) *
        Real.sqrt (i.1.weight / (δ * j.weight)) = i.1.weight / (δ * j.weight) := fun i =>
      Real.mul_self_sqrt (div_nonneg i.1.weight_pos.le (mul_pos hδ.pos j.weight_pos).le)
    rw [Finset.sum_congr rfl fun i _ => hsq i, ← Finset.sum_div, sum_step_weight hδ j,
      div_self (mul_pos hδ.pos j.weight_pos).ne', Complex.ofReal_one]
  · rw [Matrix.one_apply_ne h]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [excursion_eq_zero fun i' hi' => h ?_, mul_zero]
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 hi'
    exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq h2)).2

/-- The Jones projection on the steps `k` and `k + 1`. -/
noncomputable def proj (k : ℕ) : Level δ (k + 2) := fun j => excursion k j * (excursion k j)ᴴ

theorem star_proj (k : ℕ) : star (proj (δ := δ) k) = proj k := by
  funext j
  simp [proj, Matrix.star_eq_conjTranspose]

theorem proj_mul_proj (hδ : IsAdmissible δ) (k : ℕ) : proj (δ := δ) k * proj k = proj k := by
  funext j
  change excursion k j * (excursion k j)ᴴ * (excursion k j * (excursion k j)ᴴ) = _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (excursion k j)ᴴ, excursion_isometry hδ,
    Matrix.one_mul]
  rfl

theorem up_up_mul_excursion {k : ℕ} (X : Level δ k) (j : Vertex δ) :
    up (up X) j * excursion k j = excursion k j * X j := by
  ext ⟨i, v⟩ w'
  obtain ⟨i₂, z⟩ := v
  refine Matrix.mul_apply.trans (Eq.trans ?_ Matrix.mul_apply.symm)
  simp_rw [mul_comm (up (up X) j _ _)]
  rw [sum_excursion_mul (fun u => up (up X) j ⟨i, ⟨i₂, z⟩⟩ u) w']
  have hne : ∀ i' : Step j, i ≠ i' → up (up X) j ⟨i, ⟨i₂, z⟩⟩ (back i' w') = 0 := fun i' h =>
    up_apply_ne _ h _ _
  rw [Finset.sum_eq_single i (fun i' _ h => by rw [hne i' h.symm, mul_zero]) (by simp), back,
    up_apply_same]
  by_cases h2 : i₂ = ⟨j, i.2.symm⟩
  · subst h2
    rw [up_apply_same, Finset.sum_eq_single z (fun b _ hb => ?_) (by simp)]
    · rw [show (⟨i, ⟨⟨j, i.2.symm⟩, z⟩⟩ : Walk (k + 2) j) = back i z from rfl, excursion_back]
    · rw [excursion_eq_zero fun i' hi' => hb ?_, zero_mul]
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 hi'
      exact (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq h3)).2).symm
  · rw [up_apply_ne _ h2, mul_zero, eq_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [excursion_eq_zero fun i' hi' => h2 ?_, zero_mul]
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 hi'
    exact (Sigma.mk.inj_iff.1 (eq_of_heq h3)).1

theorem excursion_mul_up_up {k : ℕ} (X : Level δ k) (j : Vertex δ) :
    (excursion k j)ᴴ * up (up X) j = X j * (excursion k j)ᴴ := by
  have h := congrArg Matrix.conjTranspose (up_up_mul_excursion (star X) j)
  have e : (up (up (star X)) j)ᴴ = up (up X) j := by
    rw [up_conjTranspose]
    congr 1
    funext i
    rw [up_conjTranspose]
    congr 1
    funext i'
    exact Matrix.conjTranspose_conjTranspose _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, e] at h
  rw [h]
  congr 1
  exact Matrix.conjTranspose_conjTranspose _

/-- A Jones projection commutes with what only sees the steps before it. -/
theorem up_up_mul_proj {k : ℕ} (X : Level δ k) (j : Vertex δ) :
    up (up X) j * proj k j = proj k j * up (up X) j := by
  rw [proj, ← Matrix.mul_assoc, up_up_mul_excursion, Matrix.mul_assoc, Matrix.mul_assoc,
    excursion_mul_up_up]

/-- Two excursions overlapping in one step compose to `δ⁻¹`. -/
theorem excursion_succ_mul_up_excursion (hδ : IsAdmissible δ) (k : ℕ) (j : Vertex δ) :
    (excursion (k + 1) j)ᴴ * up (excursion k) j = ((δ⁻¹ : ℝ) : ℂ) • 1 := by
  ext ⟨l, z⟩ ⟨i, w⟩
  rw [conjTranspose_excursion_mul]
  rw [Finset.sum_eq_single i (fun i' _ h => by
    rw [back, up_apply_ne _ h, mul_zero]) (by simp), back, up_apply_same, Matrix.smul_apply]
  by_cases h : (⟨l, z⟩ : Walk (k + 1) j) = ⟨i, w⟩
  · obtain ⟨rfl, hz⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq hz
    rw [show (⟨⟨j, l.2.symm⟩, ⟨l, z⟩⟩ : Walk (k + 2) l.1) = back ⟨j, l.2.symm⟩ z from rfl,
      excursion_back, ← Complex.ofReal_mul, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    congr 1
    rw [← Real.sqrt_mul (div_nonneg l.1.weight_pos.le (mul_pos hδ.pos j.weight_pos).le)]
    have : l.1.weight / (δ * j.weight) * (j.weight / (δ * l.1.weight)) = δ⁻¹ ^ 2 := by
      have := j.weight_pos.ne'
      have := l.1.weight_pos.ne'
      have := hδ.pos.ne'
      field_simp
    rw [this, Real.sqrt_sq (inv_pos.2 hδ.pos).le]
  · rw [Matrix.one_apply_ne h, smul_zero, excursion_eq_zero fun i' hi' => h ?_, mul_zero]
    obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 hi'
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 hi'
    obtain ⟨h3, h4⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
    exact Walk.tail_injective (Sigma.mk.inj_iff.2 ⟨congrArg Subtype.val h3, h4⟩)

theorem proj_succ_up_proj_succ (hδ : IsAdmissible δ) (k : ℕ) (j : Vertex δ) :
    proj (k + 1) j * up (proj k) j * proj (k + 1) j =
      (((δ ^ 2)⁻¹ : ℝ) : ℂ) • proj (k + 1) j := by
  set X := (excursion (k + 1) j)ᴴ * up (excursion k) j with hX
  have hadj : up (fun i => (excursion k i)ᴴ) j * excursion (k + 1) j = Xᴴ := by
    rw [hX, Matrix.conjTranspose_mul, up_conjTranspose, Matrix.conjTranspose_conjTranspose]
  calc proj (k + 1) j * up (proj k) j * proj (k + 1) j
      = excursion (k + 1) j * (X * (up (fun i => (excursion k i)ᴴ) j * excursion (k + 1) j)) *
          (excursion (k + 1) j)ᴴ := by
        rw [show proj (δ := δ) k = fun i => excursion k i * (excursion k i)ᴴ from rfl, ← up_mul]
        simp only [proj, hX, Matrix.mul_assoc]
    _ = _ := by
        rw [hadj, hX, excursion_succ_mul_up_excursion hδ k j]
        simp [proj, smul_smul, pow_two]

theorem up_proj_succ_up (hδ : IsAdmissible δ) (k : ℕ) (j : Vertex δ) :
    up (proj k) j * proj (k + 1) j * up (proj k) j = (((δ ^ 2)⁻¹ : ℝ) : ℂ) • up (proj k) j := by
  set X := (excursion (k + 1) j)ᴴ * up (excursion k) j with hX
  have hadj : up (fun i => (excursion k i)ᴴ) j * excursion (k + 1) j = Xᴴ := by
    rw [hX, Matrix.conjTranspose_mul, up_conjTranspose, Matrix.conjTranspose_conjTranspose]
  calc up (proj k) j * proj (k + 1) j * up (proj k) j
      = up (excursion k) j * ((up (fun i => (excursion k i)ᴴ) j * excursion (k + 1) j) * X) *
          up (fun i => (excursion k i)ᴴ) j := by
        rw [show proj (δ := δ) k = fun i => excursion k i * (excursion k i)ᴴ from rfl, ← up_mul]
        simp only [proj, hX, Matrix.mul_assoc]
    _ = _ := by
        rw [hadj, hX, excursion_succ_mul_up_excursion hδ k j,
          show proj (δ := δ) k = fun i => excursion k i * (excursion k i)ᴴ from rfl, ← up_mul]
        simp [smul_smul, pow_two]

end Canon.PathModel
