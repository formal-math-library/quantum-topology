import Canon.Lemmas.JonesRep.PathModel
import Canon.Published.PathAlgebra.StringAlgebra
import Canon.Published.Subfactor.PathAlgebra
import Mathlib.Algebra.BigOperators.Field

/-!
# Tests for path algebras

The generators satisfy the relations of Temperley and Lieb, with the modulus as loop value; divided
by it they are projections. The Markov trace is a faithful normalised positive trace, it is
compatible with the inclusions, and it has the Markov property. For the line graph with the vertices
`1, …, r - 1` and the paths from `1`, the generators are the matrices `JonesRep.tl` of the path
model of Aharonov, Jones and Landau, and the weight of a path which ends at `ℓ` is
`λ_ℓ / (d ^ n λ_1)`. With one edge from `⋆` the path algebras are the string algebras of a graph
with a base vertex, `Published.PathAlgebra.StringAlgebra`, with the same inclusions.
-/

namespace Published.Subfactor

namespace PathAlgebraSanity

open MarkovDiagram BipartiteMultigraph

section General

variable {V : Type*} [Fintype V] {D : MarkovDiagram V} {n : ℕ}

/-! ### Sums over edges -/

/-- The weights are positive. -/
theorem weight_pos (v : V) : 0 < D.weight v := D.isPerronFrobenius.2.1 v

/-- The modulus is positive. -/
theorem modulus_pos : 0 < D.modulus := D.isPerronFrobenius.1

/-- The darts which leave `v` and a function on them. -/
theorem sum_darts (v : V) [Fintype {e : D.Dart // e.src = v}] (f : V → ℝ) :
    ∑ e : {e : D.Dart // e.src = v}, f e.1.dst = ∑ w, (D.adj v w : ℝ) * f w := by
  classical
  let ε : {e : D.Dart // e.src = v} ≃ Σ w : V, Fin (D.adj v w) :=
    { toFun e := ⟨e.1.dst, Fin.cast (by rw [e.2]) e.1.index⟩
      invFun e := ⟨⟨v, e.1, e.2⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨s, t, k⟩, rfl⟩
        rfl
      right_inv := by
        rintro ⟨w, k⟩
        rfl }
  refine (Fintype.sum_equiv ε _ (fun e => f e.1) fun e => rfl).trans ?_
  rw [Fintype.sum_sigma]
  simp

/-- The weights at the far ends of the edges which leave `v` add up to the modulus times the
weight of `v`. -/
theorem sum_darts_weight (v : V) [Fintype {e : D.Dart // e.src = v}] :
    ∑ e : {e : D.Dart // e.src = v}, D.weight e.1.dst = D.modulus * D.weight v := by
  rw [sum_darts, D.isPerronFrobenius.2.2 v]

/-! ### Paths which turn back -/

/-- Change of a path between the vertices `i` and `i + 2`. -/
def turn (p : D.LevelPath (n + 2)) (i : Fin (n + 1)) (hp : p.dart i.succ = (p.dart i.castSucc).rev)
    (e : D.Dart) (he : e.src = (p.dart i.castSucc).src) : D.LevelPath (n + 2) where
  first := p.first
  vertex := Function.update p.vertex i.castSucc.succ e.dst
  dart := Function.update (Function.update p.dart i.castSucc e) i.succ e.rev
  vertex_zero := by
    rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, p.vertex_zero]
  src_dart j := by
    by_cases h₁ : j = i.succ
    · subst h₁
      rw [Function.update_self, ← Fin.succ_castSucc, Function.update_self]
      rfl
    · have h₁' : j.castSucc ≠ i.castSucc.succ := fun h => h₁ (Fin.castSucc_injective _ h)
      rw [Function.update_of_ne h₁, Function.update_of_ne h₁']
      by_cases h₀ : j = i.castSucc
      · subst h₀
        rw [Function.update_self, he, p.src_dart]
      · rw [Function.update_of_ne h₀, p.src_dart]
  dst_dart j := by
    by_cases h₁ : j = i.succ
    · subst h₁
      have h₂ : i.succ.succ ≠ i.castSucc.succ := by simp [Fin.ext_iff]
      rw [Function.update_self, Function.update_of_ne h₂, ← p.dst_dart, hp]
      exact he
    · rw [Function.update_of_ne h₁]
      by_cases h₀ : j = i.castSucc
      · subst h₀
        rw [Function.update_self, Function.update_self]
      · have h₂ : j.succ ≠ i.castSucc.succ := fun h => h₀ (Fin.succ_injective _ h)
        rw [Function.update_of_ne h₀, Function.update_of_ne h₂, p.dst_dart]

open LevelPath

variable {i : Fin (n + 1)} {p q r : D.LevelPath (n + 2)}

/-- The changed path has the given edge at the step `i`. -/
theorem turn_dart (hp : p.dart i.succ = (p.dart i.castSucc).rev) {e : D.Dart}
    (he : e.src = (p.dart i.castSucc).src) : (turn p i hp e he).dart i.castSucc = e := by
  have h : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  simp only [turn]
  rw [Function.update_of_ne h, Function.update_self]

/-- The changed path agrees with the old one at the other steps and comes back in the same way. -/
theorem related_turn (hp : p.dart i.succ = (p.dart i.castSucc).rev) {e : D.Dart}
    (he : e.src = (p.dart i.castSucc).src) : Related i p (turn p i hp e he) := by
  refine ⟨rfl, fun j h₀ h₁ => ?_, hp, ?_⟩
  · simp only [turn]
    rw [Function.update_of_ne h₁, Function.update_of_ne h₀]
  · rw [turn_dart]
    simp only [turn]
    rw [Function.update_self]

/-- The relation of two paths which enters the generators is symmetric. -/
theorem related_symm (h : Related i p q) : Related i q p :=
  ⟨h.1.symm, fun j h₀ h₁ => (h.2.1 j h₀ h₁).symm, h.2.2.2, h.2.2.1⟩

/-- The relation of two paths which enters the generators is transitive. -/
theorem related_trans (h : Related i p q) (h' : Related i q r) : Related i p r :=
  ⟨h.1.trans h'.1, fun j h₀ h₁ => (h.2.1 j h₀ h₁).trans (h'.2.1 j h₀ h₁), h.2.2.1, h'.2.2.2⟩

/-- Related paths are at the same vertex before the step `i`. -/
theorem related_src (h : Related i p q) : (p.dart i.castSucc).src = (q.dart i.castSucc).src := by
  rw [p.src_dart, q.src_dart, h.vertex_eq (by simp [Fin.ext_iff])]

/-- A path related to `p` is determined by its edge at the step `i`. -/
theorem eq_of_related (h : Related i p q) (h' : p.dart i.castSucc = q.dart i.castSucc) : p = q := by
  refine LevelPath.ext_dart h.1 fun j => ?_
  by_cases h₁ : j = i.succ
  · rw [h₁, h.2.2.1, h.2.2.2, h']
  · by_cases h₀ : j = i.castSucc
    · rw [h₀, h']
    · exact h.2.1 j h₀ h₁

open Classical in
/-- The weights of the vertices which the paths related to `p` visit between the steps `i` and
`i + 1` add up to the modulus times the weight of the vertex before them. -/
theorem sum_related (hp : p.dart i.succ = (p.dart i.castSucc).rev) :
    ∑ r with Related i p r, D.weight (r.dart i.castSucc).dst =
      D.modulus * D.weight (p.dart i.castSucc).src := by
  have := finite_dart (D := D)
  have := Fintype.ofFinite {e : D.Dart // e.src = (p.dart i.castSucc).src}
  rw [← sum_darts_weight]
  refine Finset.sum_bij' (fun r hr => ⟨r.dart i.castSucc, (related_src (by simpa using hr)).symm⟩)
    (fun e _ => turn p i hp e.1 e.2) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    exact Finset.mem_univ _
  · intro e _
    simpa using related_turn hp e.2
  · intro r hr
    have hr' : Related i p r := by simpa using hr
    exact eq_of_related (related_trans (related_symm (related_turn hp (related_src hr').symm)) hr')
      (turn_dart hp _)
  · intro e _
    exact Subtype.ext (turn_dart hp e.2)
  · intro r _
    rfl

open Classical in
/-- The entry of a generator at two paths, a real number. -/
noncomputable def entry (i : Fin (n + 1)) (p q : D.LevelPath (n + 2)) : ℝ :=
  if Related i p q then
    √(D.weight (p.dart i.castSucc).dst * D.weight (q.dart i.castSucc).dst) /
      D.weight (p.dart i.castSucc).src
  else 0

/-- The entries of a generator are real. -/
theorem generator_apply (i : Fin (n + 1)) (p q : D.LevelPath (n + 2)) :
    (D.generator n i).1 p q = (entry i p q : ℂ) := by
  classical
  change ite _ _ _ = ((ite _ _ _ : ℝ) : ℂ)
  rw [apply_ite Complex.ofReal, Complex.ofReal_zero]

/-- The entry at two related paths. -/
theorem entry_of_related (h : Related i p q) : entry i p q =
    √(D.weight (p.dart i.castSucc).dst * D.weight (q.dart i.castSucc).dst) /
      D.weight (p.dart i.castSucc).src :=
  if_pos h

/-- The entry vanishes at two paths which are not related. -/
theorem entry_of_not_related (h : ¬Related i p q) : entry i p q = 0 :=
  if_neg h

/-- The matrix of a generator is symmetric. -/
theorem entry_comm : entry i p q = entry i q p := by
  by_cases h : Related i p q
  · rw [entry_of_related h, entry_of_related (related_symm h), related_src h, mul_comm]
  · rw [entry_of_not_related h, entry_of_not_related fun h' => h (related_symm h')]

/-- The product of two generators, entry by entry. -/
theorem generator_mul_generator_apply (i j : Fin (n + 1)) (p q : D.LevelPath (n + 2)) :
    (D.generator n i * D.generator n j).1 p q = (∑ r, entry i p r * entry j r q : ℝ) := by
  change ((D.generator n i).1 * (D.generator n j).1) p q = _
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [generator_apply, generator_apply, Complex.ofReal_mul]

/-- The square of a generator, entry by entry. -/
theorem sum_entry_mul_entry (i : Fin (n + 1)) (p q : D.LevelPath (n + 2)) :
    ∑ r, entry i p r * entry i r q = D.modulus * entry i p q := by
  classical
  by_cases h : Related i p q
  · have hz : 0 < D.weight (p.dart i.castSucc).src := weight_pos _
    have hp : 0 < D.weight (p.dart i.castSucc).dst := weight_pos _
    have hq : 0 < D.weight (q.dart i.castSucc).dst := weight_pos _
    have key : ∀ r, entry i p r * entry i r q = if Related i p r then
        √(D.weight (p.dart i.castSucc).dst * D.weight (q.dart i.castSucc).dst) /
          D.weight (p.dart i.castSucc).src ^ 2 * D.weight (r.dart i.castSucc).dst else 0 := by
      intro r
      split_ifs with hr
      · have hr' : 0 < D.weight (r.dart i.castSucc).dst := weight_pos _
        rw [entry_of_related hr, entry_of_related (related_trans (related_symm hr) h),
          ← related_src hr, Real.sqrt_mul hp.le, Real.sqrt_mul hr'.le, Real.sqrt_mul hp.le]
        have h2 := Real.mul_self_sqrt hr'.le
        field_simp
        linear_combination h2
      · rw [entry_of_not_related hr, zero_mul]
    rw [Finset.sum_congr rfl fun r _ => key r, ← Finset.sum_filter, ← Finset.mul_sum,
      sum_related h.2.2.1, entry_of_related h]
    field_simp
  · rw [entry_of_not_related h, mul_zero]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : Related i p r
    · rw [entry_of_not_related fun h' => h (related_trans hr h'), mul_zero]
    · rw [entry_of_not_related hr, zero_mul]

/-- `F_i ^ 2 = d F_i`. -/
theorem generator_mul_self (i : Fin (n + 1)) :
    D.generator n i * D.generator n i = (D.modulus : ℂ) • D.generator n i := by
  refine Subtype.ext (Matrix.ext fun p q => ?_)
  rw [generator_mul_generator_apply, sum_entry_mul_entry, Complex.ofReal_mul, ← generator_apply]
  rfl

/-- An edge is determined by the same edge with the other direction. -/
theorem rev_injective {e f : D.Dart} (h : e.rev = f.rev) : e = f := by
  rw [← e.rev_rev, h, f.rev_rev]

/-- The product of three generators, entry by entry. -/
theorem generator_mul_generator_mul_generator_apply (i j k : Fin (n + 1))
    (p q : D.LevelPath (n + 2)) :
    (D.generator n i * D.generator n j * D.generator n k).1 p q =
      (∑ s, (∑ r, entry i p r * entry j r s) * entry k s q : ℝ) := by
  change ((D.generator n i * D.generator n j).1 * (D.generator n k).1) p q = _
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [generator_mul_generator_apply, generator_apply, Complex.ofReal_mul]

/-- The relation `F_i F_j F_i = F_i`, when the paths which turn back at both places are known. -/
theorem generator_mul_mul_of_forall {i j : Fin (n + 1)}
    (h₁ : ∀ r s : D.LevelPath (n + 2), r.dart i.succ = (r.dart i.castSucc).rev →
      s.dart i.succ = (s.dart i.castSucc).rev → Related j r s → r = s)
    (h₂ : ∀ p : D.LevelPath (n + 2), p.dart i.succ = (p.dart i.castSucc).rev →
      ∃ r₀, Related i p r₀ ∧ Related j r₀ r₀ ∧
        (r₀.dart j.castSucc).src = (r₀.dart i.castSucc).dst ∧
        (r₀.dart j.castSucc).dst = (r₀.dart i.castSucc).src ∧
        ∀ r, Related i p r → r.dart j.succ = (r.dart j.castSucc).rev → r = r₀) :
    D.generator n i * D.generator n j * D.generator n i = D.generator n i := by
  refine Subtype.ext (Matrix.ext fun p q => ?_)
  rw [generator_mul_generator_mul_generator_apply, generator_apply]
  congr 1
  by_cases h : Related i p q
  · obtain ⟨r₀, hr₀, hj, hs, ht, hu⟩ := h₂ p h.2.2.1
    rw [Finset.sum_eq_single r₀, Finset.sum_eq_single r₀]
    · have hz : 0 < D.weight (p.dart i.castSucc).src := weight_pos _
      have hp : 0 < D.weight (p.dart i.castSucc).dst := weight_pos _
      have hr : 0 < D.weight (r₀.dart i.castSucc).dst := weight_pos _
      rw [entry_of_related h, entry_of_related hr₀, entry_of_related hj,
        entry_of_related (related_trans (related_symm hr₀) h), hs, ht, ← related_src hr₀,
        Real.sqrt_mul_self hz.le, Real.sqrt_mul hp.le, Real.sqrt_mul hr.le, Real.sqrt_mul hp.le]
      have h2 := Real.mul_self_sqrt hr.le
      field_simp
      linear_combination √(D.weight (q.dart i.castSucc).dst) * h2
    · intro r _ hr
      by_cases h' : Related i p r
      · rw [entry_of_not_related (i := j) fun h'' => hr (hu r h' h''.2.2.1), mul_zero]
      · rw [entry_of_not_related h', zero_mul]
    · simp
    · intro s _ hs
      by_cases h' : Related i s q
      · rw [Finset.sum_eq_zero, zero_mul]
        intro r _
        by_cases hr : Related i p r
        · by_cases hrs : Related j r s
          · exact absurd ((h₁ r s hr.2.2.2 h'.2.2.1 hrs).symm.trans (hu r hr hrs.2.2.1)) hs
          · rw [entry_of_not_related hrs, mul_zero]
        · rw [entry_of_not_related hr, zero_mul]
      · rw [entry_of_not_related h', mul_zero]
    · simp
  · rw [entry_of_not_related h]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h' : Related i s q
    · rw [Finset.sum_eq_zero, zero_mul]
      intro r _
      by_cases hr : Related i p r
      · by_cases hrs : Related j r s
        · exact absurd (related_trans hr (h₁ r s hr.2.2.2 h'.2.2.1 hrs ▸ h')) h
        · rw [entry_of_not_related hrs, mul_zero]
      · rw [entry_of_not_related hr, zero_mul]
    · rw [entry_of_not_related h', mul_zero]

/-- A path which comes back after the step `i + 1` can be changed to take any other edge there
and back. -/
theorem exists_related (hp : p.dart i.succ = (p.dart i.castSucc).rev) {e : D.Dart}
    (he : e.src = (p.dart i.castSucc).src) : ∃ r, Related i p r ∧ r.dart i.castSucc = e :=
  ⟨turn p i hp e he, related_turn hp he, turn_dart hp he⟩

/-- `F_i F_{i + 1} F_i = F_i`. -/
theorem generator_mul_succ_mul (i : Fin n) :
    D.generator n i.castSucc * D.generator n i.succ * D.generator n i.castSucc =
      D.generator n i.castSucc := by
  have n₁ : i.castSucc.castSucc ≠ i.succ.castSucc := by simp [Fin.ext_iff]
  have n₂ : i.castSucc.castSucc ≠ i.succ.succ := by simp [Fin.ext_iff]; omega
  have n₃ : i.succ.succ ≠ i.castSucc.succ := by simp [Fin.ext_iff]
  refine generator_mul_mul_of_forall (fun r s hr hs h => ?_) fun p hp => ?_
  · refine eq_of_related h ?_
    rw [← Fin.succ_castSucc, hr, hs, h.2.1 _ n₁ n₂]
  · have he : (p.dart i.succ.succ).src = (p.dart i.castSucc.castSucc).src := by
      rw [p.src_dart, ← Fin.succ_castSucc, ← p.dst_dart, ← Fin.succ_castSucc, hp]
      rfl
    obtain ⟨r₀, h, hd⟩ := exists_related hp he
    have h₂ : r₀.dart i.succ.succ = p.dart i.succ.succ := (h.2.1 _ n₂.symm n₃).symm
    have h₁ : r₀.dart i.succ.castSucc = (p.dart i.succ.succ).rev := by
      rw [← Fin.succ_castSucc, h.2.2.2, hd]
    refine ⟨r₀, h, ⟨rfl, fun _ _ _ => rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [h₁, h₂, Dart.rev_rev]
    · rw [h₁, h₂, Dart.rev_rev]
    · rw [h₁, hd]
      rfl
    · rw [h₁, hd]
      rfl
    · intro r hr hr'
      refine eq_of_related (related_trans (related_symm hr) h) ?_
      rw [hd, hr.2.1 _ n₂.symm n₃, hr', ← Fin.succ_castSucc, hr.2.2.2, Dart.rev_rev]

/-- `F_{i + 1} F_i F_{i + 1} = F_{i + 1}`. -/
theorem generator_succ_mul_mul_succ (i : Fin n) :
    D.generator n i.succ * D.generator n i.castSucc * D.generator n i.succ =
      D.generator n i.succ := by
  have n₁ : i.castSucc.castSucc ≠ i.succ.castSucc := by simp [Fin.ext_iff]
  have n₂ : i.castSucc.castSucc ≠ i.succ.succ := by simp [Fin.ext_iff]; omega
  have n₃ : i.succ.succ ≠ i.castSucc.succ := by simp [Fin.ext_iff]
  refine generator_mul_mul_of_forall (fun r s hr hs h => ?_) fun p hp => ?_
  · refine eq_of_related h (rev_injective ?_)
    rw [← h.2.2.1, ← h.2.2.2, Fin.succ_castSucc]
    refine rev_injective ?_
    rw [← hr, ← hs, h.2.1 _ n₂.symm n₃]
  · have he : (p.dart i.castSucc.castSucc).rev.src = (p.dart i.succ.castSucc).src := by
      rw [p.src_dart, ← Fin.succ_castSucc, ← Fin.succ_castSucc, ← p.dst_dart]
      rfl
    obtain ⟨r₀, h, hd⟩ := exists_related hp he
    have h₀ : r₀.dart i.castSucc.castSucc = p.dart i.castSucc.castSucc := (h.2.1 _ n₁ n₂).symm
    refine ⟨r₀, h, ⟨rfl, fun _ _ _ => rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Fin.succ_castSucc, hd, h₀]
    · rw [Fin.succ_castSucc, hd, h₀]
    · rw [hd, h₀]
      rfl
    · rw [hd, h₀]
      rfl
    · intro r hr hr'
      refine eq_of_related (related_trans (related_symm hr) h) ?_
      rw [hd, ← Fin.succ_castSucc, hr', hr.2.1 _ n₁ n₂]

/-- Changes at distant places can be made in the other order. -/
theorem exists_related_related {i j : Fin (n + 1)} (hij : (i : ℕ) + 2 ≤ j) (h : Related i p r)
    (h' : Related j r q) : ∃ r', Related i q r' ∧ Related j r' p ∧
      entry i p r * entry j r q = entry i q r' * entry j r' p := by
  have n₁ : i.castSucc ≠ j.castSucc := by simp [Fin.ext_iff]; omega
  have n₂ : i.castSucc ≠ j.succ := by simp [Fin.ext_iff]; omega
  have n₃ : i.succ ≠ j.castSucc := by simp [Fin.ext_iff]; omega
  have n₄ : i.succ ≠ j.succ := by simp [Fin.ext_iff]; omega
  have hq : q.dart i.succ = (q.dart i.castSucc).rev := by
    rw [← h'.2.1 _ n₁ n₂, ← h'.2.1 _ n₃ n₄, h.2.2.2]
  have he : (p.dart i.castSucc).src = (q.dart i.castSucc).src := by
    rw [related_src h, h'.2.1 _ n₁ n₂]
  obtain ⟨r', hr', hd⟩ := exists_related hq he
  have hj : Related j r' p := by
    refine ⟨hr'.1.symm.trans (h'.1.symm.trans h.1.symm), fun k h₀ h₁ => ?_, ?_, ?_⟩
    · by_cases k₀ : k = i.castSucc
      · rw [k₀, hd]
      · by_cases k₁ : k = i.succ
        · rw [k₁, hr'.2.2.2, hd, h.2.2.1]
        · rw [← hr'.2.1 k k₀ k₁, ← h'.2.1 k h₀ h₁, h.2.1 k k₀ k₁]
    · rw [← hr'.2.1 _ n₁.symm n₃.symm, ← hr'.2.1 _ n₂.symm n₄.symm, h'.2.2.2]
    · rw [h.2.1 _ n₁.symm n₃.symm, h.2.1 _ n₂.symm n₄.symm, h'.2.2.1]
  refine ⟨r', hr', hj, ?_⟩
  rw [entry_of_related h, entry_of_related h', entry_of_related hr', entry_of_related hj, hd,
    ← h'.2.1 _ n₁ n₂, ← related_src h, ← hr'.2.1 _ n₁.symm n₃.symm, ← related_src h',
    mul_comm (D.weight (r.dart i.castSucc).dst), ← h.2.1 _ n₁.symm n₃.symm,
    mul_comm (D.weight (q.dart j.castSucc).dst)]

/-- Two changes at distant places determine the path between them. -/
theorem eq_of_related_of_related {i j : Fin (n + 1)} (hij : (i : ℕ) + 2 ≤ j)
    {r' : D.LevelPath (n + 2)} (h : Related i p r) (h' : Related j r q) (hr : Related i p r')
    (hr' : Related j r' q) : r = r' := by
  have n₁ : i.castSucc ≠ j.castSucc := by simp [Fin.ext_iff]; omega
  have n₂ : i.castSucc ≠ j.succ := by simp [Fin.ext_iff]; omega
  refine eq_of_related (related_trans (related_symm h) hr) ?_
  rw [h'.2.1 _ n₁ n₂, hr'.2.1 _ n₁ n₂]

/-- The matrix of a product of distant generators is symmetric. -/
theorem sum_entry_mul_entry_comm {i j : Fin (n + 1)} (hij : (i : ℕ) + 2 ≤ j)
    (p q : D.LevelPath (n + 2)) :
    ∑ r, entry i p r * entry j r q = ∑ r, entry i q r * entry j r p := by
  have zero : ∀ p q : D.LevelPath (n + 2), (¬∃ r, Related i p r ∧ Related j r q) →
      ∑ r, entry i p r * entry j r q = 0 := by
    intro p q h
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : Related i p r
    · rw [entry_of_not_related fun h' => h ⟨r, hr, h'⟩, mul_zero]
    · rw [entry_of_not_related hr, zero_mul]
  have single : ∀ (p q r : D.LevelPath (n + 2)), Related i p r → Related j r q →
      ∑ s, entry i p s * entry j s q = entry i p r * entry j r q := by
    intro p q r h h'
    refine Finset.sum_eq_single r (fun s _ hs => ?_) fun h => absurd (Finset.mem_univ r) h
    by_cases h₁ : Related i p s
    · by_cases h₂ : Related j s q
      · exact absurd (eq_of_related_of_related hij h₁ h₂ h h') hs
      · rw [entry_of_not_related h₂, mul_zero]
    · rw [entry_of_not_related h₁, zero_mul]
  by_cases h : ∃ r, Related i p r ∧ Related j r q
  · obtain ⟨r, h, h'⟩ := h
    obtain ⟨r', h₁, h₂, h₃⟩ := exists_related_related hij h h'
    rw [single p q r h h', single q p r' h₁ h₂, h₃]
  · rw [zero p q h, zero q p]
    rintro ⟨r, h₁, h₂⟩
    obtain ⟨r', h₁', h₂', -⟩ := exists_related_related hij h₁ h₂
    exact h ⟨r', h₁', h₂'⟩

/-- Distant generators commute. -/
theorem generator_mul_comm {i j : Fin (n + 1)} (hij : (i : ℕ) + 2 ≤ j) :
    D.generator n i * D.generator n j = D.generator n j * D.generator n i := by
  refine Subtype.ext (Matrix.ext fun p q => ?_)
  rw [generator_mul_generator_apply, generator_mul_generator_apply, sum_entry_mul_entry_comm hij]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm, entry_comm, entry_comm (i := i)]

/-- The generators are self-adjoint. -/
theorem star_generator (i : Fin (n + 1)) : star (D.generator n i) = D.generator n i := by
  refine Subtype.ext (Matrix.ext fun p q => ?_)
  change star ((D.generator n i).1 q p) = _
  rw [generator_apply, generator_apply, entry_comm]
  exact Complex.conj_ofReal _

/-- The Jones projections are projections. -/
theorem isStarProjection_jonesProjection (i : Fin (n + 1)) :
    IsStarProjection (D.jonesProjection n i) := by
  have hd : (D.modulus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 modulus_pos.ne'
  constructor
  · change _ • _ * _ • _ = _ • _
    rw [smul_mul_smul_comm, generator_mul_self, smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one]
  · change star (_ • _) = _ • _
    rw [star_smul, star_generator]
    congr 1
    rw [star_inv₀]
    exact congrArg _ (Complex.conj_ofReal _)

/-- `e_i e_{i + 1} e_i = d⁻² e_i` for the Jones projections. -/
theorem jonesProjection_mul_succ_mul (i : Fin n) :
    D.jonesProjection n i.castSucc * D.jonesProjection n i.succ * D.jonesProjection n i.castSucc =
      ((D.modulus : ℂ) ^ 2)⁻¹ • D.jonesProjection n i.castSucc := by
  have h : ∀ j, D.jonesProjection n j = (D.modulus : ℂ)⁻¹ • D.generator n j := fun _ => rfl
  rw [h, h, smul_mul_smul_comm, smul_mul_smul_comm, generator_mul_succ_mul, smul_smul]
  congr 1
  rw [sq, mul_inv]

/-! ### Levels -/

/-- The paths of an even level end at even vertices, those of an odd level at odd vertices. -/
theorem side_last (p : D.LevelPath n) : D.side p.last = n.bodd := by
  induction n with
  | zero =>
    change D.side (p.vertex 0) = false
    rw [p.vertex_zero]
    exact D.side_of_dim_ne_zero _ p.first.2.pos.ne'
  | succ n ih =>
    have h := D.side_ne _ _ (p.dart (Fin.last n)).index.pos.ne'
    rw [← p.last_init, ih, p.dst_dart, Fin.succ_last] at h
    rw [Nat.bodd_succ]
    exact (Bool.not_eq.2 h).symm

/-- The path algebra contains the matrix units at two paths with a common end, and no others. -/
theorem single_mem_pathAlgebra_iff (p q : D.LevelPath n) :
    Matrix.single p q (1 : ℂ) ∈ D.pathAlgebra n ↔ p.last = q.last := by
  constructor
  · intro h
    by_contra h'
    exact one_ne_zero ((Matrix.single_apply_same p q (1 : ℂ)).symm.trans (h p q h'))
  · intro h r s hrs
    refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
    rintro ⟨rfl, rfl⟩
    exact hrs h

/-! ### The trace -/

/-- Adding a step and taking it away again changes nothing. -/
theorem init_snoc (s : D.LevelPath n) (e : D.Dart) (h : e.src = s.last) : (s.snoc e h).init = s :=
  LevelPath.ext_dart rfl fun i => by simp [LevelPath.snoc, LevelPath.init]

/-- The last step of a longer path. -/
theorem dart_snoc (s : D.LevelPath n) (e : D.Dart) (h : e.src = s.last) :
    (s.snoc e h).dart (Fin.last n) = e := by
  simp [LevelPath.snoc]

/-- The end of a longer path. -/
theorem last_snoc (s : D.LevelPath n) (e : D.Dart) (h : e.src = s.last) :
    (s.snoc e h).last = e.dst := by
  simp [LevelPath.snoc, LevelPath.last]

/-- A path is put together from its last step and the steps before it. -/
theorem snoc_init (p : D.LevelPath (n + 1)) :
    p.init.snoc (p.dart (Fin.last n)) p.last_init.symm = p := by
  refine LevelPath.ext_dart rfl fun i => ?_
  induction i using Fin.lastCases with
  | last => simp [LevelPath.snoc]
  | cast i => simp [LevelPath.snoc, LevelPath.init]

/-- A sum over the paths of the next level is a sum over paths and edges which can follow them. -/
theorem sum_levelPath_succ (f : D.LevelPath (n + 1) → ℂ)
    [∀ v, Fintype {e : D.Dart // e.src = v}] :
    ∑ p, f p = ∑ s : D.LevelPath n, ∑ e : {e : D.Dart // e.src = s.last}, f (s.snoc e.1 e.2) := by
  rw [← Fintype.sum_sigma' fun (s : D.LevelPath n) (e : {e : D.Dart // e.src = s.last}) =>
    f (s.snoc e.1 e.2)]
  refine (Function.Bijective.sum_comp (e := fun p : Σ s : D.LevelPath n,
    {e : D.Dart // e.src = s.last} => p.1.snoc p.2.1 p.2.2) ⟨?_, fun p => ?_⟩ f).symm
  · rintro ⟨s, e, he⟩ ⟨s', e', he'⟩ h
    obtain rfl : s = s' := by
      rw [← init_snoc s e he, ← init_snoc s' e' he']
      exact congrArg _ h
    obtain rfl : e = e' := by
      rw [← dart_snoc s e he, ← dart_snoc s e' he']
      exact congrArg (fun p : D.LevelPath (n + 1) => p.dart (Fin.last n)) h
    rfl
  · exact ⟨⟨p.init, _, p.last_init.symm⟩, snoc_init p⟩

/-- The Markov trace in terms of the weights of the paths. -/
theorem markovTrace_apply (x : D.pathAlgebra n) :
    D.markovTrace n x = ∑ p, (pathWeight p : ℂ) * x.1 p p := rfl

/-- The weight of a path depends on its end only. -/
theorem pathWeight_eq_of_last {p q : D.LevelPath n} (h : p.last = q.last) :
    pathWeight p = pathWeight q := by
  rw [pathWeight, pathWeight, h]

/-- The Markov trace is a trace. -/
theorem markovTrace_mul_comm (x y : D.pathAlgebra n) :
    D.markovTrace n (x * y) = D.markovTrace n (y * x) := by
  have h : ∀ x y : D.pathAlgebra n, D.markovTrace n (x * y) =
      ∑ p, ∑ q, (pathWeight p : ℂ) * (x.1 p q * y.1 q p) := fun x y => by
    rw [markovTrace_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum]
    rfl
  rw [h, h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : p.last = q.last
  · rw [pathWeight_eq_of_last hpq, mul_comm (x.1 q p)]
  · rw [y.2 p q hpq, mul_zero, zero_mul, mul_zero, mul_zero]

/-- The Markov trace is positive and faithful: at `x* x` it is a sum of squares with positive
weights. -/
theorem markovTrace_star_mul_self (x : D.pathAlgebra n) :
    D.markovTrace n (star x * x) = ((∑ p, ∑ q, pathWeight p * ‖x.1 q p‖ ^ 2 : ℝ) : ℂ) := by
  rw [markovTrace_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  change ∑ q, star (x.1 q p) * x.1 q p = _
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  rfl

/-- The weights of the continuations of a path add up to its own weight. -/
theorem sum_pathWeight_snoc (s : D.LevelPath n) [Fintype {e : D.Dart // e.src = s.last}] :
    ∑ e : {e : D.Dart // e.src = s.last}, pathWeight (s.snoc e.1 e.2) = pathWeight s := by
  have hd : 0 < D.modulus := modulus_pos
  have h : ∀ e : {e : D.Dart // e.src = s.last},
      pathWeight (s.snoc e.1 e.2) = D.weight e.1.dst / D.modulus ^ (n + 1) := fun e => by
    rw [pathWeight, last_snoc]
  rw [Finset.sum_congr rfl fun e _ => h e, ← Finset.sum_div, sum_darts_weight, pathWeight]
  field_simp
  ring

/-- The Markov traces of two levels agree under the inclusion. -/
theorem markovTrace_inclusion (x : D.pathAlgebra n) :
    D.markovTrace (n + 1) (D.inclusion n x) = D.markovTrace n x := by
  have := finite_dart (D := D)
  have := fun v => Fintype.ofFinite {e : D.Dart // e.src = v}
  rw [markovTrace_apply, markovTrace_apply, sum_levelPath_succ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← sum_pathWeight_snoc, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  refine (if_pos rfl).trans ?_
  rw [init_snoc]

/-- The paths of level zero are the edges from `⋆`. -/
theorem sum_levelPath_zero (f : (Σ v : V, Fin (D.dim v)) → ℂ) :
    ∑ p : D.LevelPath 0, f p.first = ∑ x, f x := by
  refine Function.Bijective.sum_comp (e := fun p : D.LevelPath 0 => p.first) ⟨fun p q h => ?_,
    fun x => ?_⟩ f
  · exact LevelPath.ext_dart h fun i => i.elim0
  · exact ⟨⟨x, fun _ => x.1, Fin.elim0, rfl, fun i => i.elim0, fun i => i.elim0⟩, rfl⟩

/-- The unit has trace one. -/
theorem markovTrace_one : D.markovTrace n 1 = 1 := by
  induction n with
  | zero =>
    have h : ∀ p : D.LevelPath 0, (pathWeight p : ℂ) * (1 : D.pathAlgebra 0).1 p p =
        (D.weight p.first.1 : ℂ) := fun p => by
      rw [← p.vertex_zero, pathWeight, pow_zero, div_one]
      exact (congrArg _ (Matrix.one_apply_eq p)).trans (mul_one _)
    rw [markovTrace_apply, Finset.sum_congr rfl fun p _ => h p,
      sum_levelPath_zero fun x => (D.weight x.1 : ℂ), Fintype.sum_sigma]
    simpa using congrArg Complex.ofReal D.sum_dim_mul_weight
  | succ n ih => rw [← map_one (D.inclusion n), markovTrace_inclusion, ih]

/-- The entries of the image under the inclusion at paths with the same last step. -/
theorem inclusion_apply_of_eq (x : D.pathAlgebra n) {p q : D.LevelPath (n + 1)}
    (h : p.dart (Fin.last n) = q.dart (Fin.last n)) :
    (D.inclusion n x).1 p q = x.1 p.init q.init := if_pos h

/-- The image under the inclusion vanishes at paths with different last steps. -/
theorem inclusion_apply_of_ne (x : D.pathAlgebra n) {p q : D.LevelPath (n + 1)}
    (h : p.dart (Fin.last n) ≠ q.dart (Fin.last n)) : (D.inclusion n x).1 p q = 0 := if_neg h

/-- The inclusions are injective. -/
theorem inclusion_injective : Function.Injective (D.inclusion n) := by
  refine fun x y h => Subtype.ext (Matrix.ext fun s t => ?_)
  by_cases hst : s.last = t.last
  · obtain ⟨e, he⟩ : ∃ e : D.Dart, e.src = s.last := by
      by_contra h'
      have : IsEmpty {e : D.Dart // e.src = s.last} := ⟨fun e => h' ⟨e.1, e.2⟩⟩
      have := Fintype.ofIsEmpty (α := {e : D.Dart // e.src = s.last})
      have h₀ := sum_darts_weight (D := D) s.last
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h₀
      exact (mul_pos modulus_pos (weight_pos _)).ne h₀
    have h₁ : ∀ z : D.pathAlgebra n, (D.inclusion n z).1 (s.snoc e he) (t.snoc e (he.trans hst)) =
        z.1 s t := fun z => by
      rw [inclusion_apply_of_eq z (by rw [dart_snoc, dart_snoc]), init_snoc, init_snoc]
    rw [← h₁, ← h₁, h]
  · rw [x.2 s t hst, y.2 s t hst]

/-- The inclusions carry the generators to generators. -/
theorem inclusion_generator (i : Fin (n + 1)) :
    D.inclusion (n + 2) (D.generator n i) = D.generator (n + 1) i.castSucc := by
  refine Subtype.ext (Matrix.ext fun p q => ?_)
  have n₁ : Fin.last (n + 2) ≠ i.castSucc.castSucc := by simp [Fin.ext_iff]; omega
  have n₂ : Fin.last (n + 2) ≠ i.castSucc.succ := by simp [Fin.ext_iff]; omega
  rw [generator_apply]
  by_cases h : p.dart (Fin.last (n + 2)) = q.dart (Fin.last (n + 2))
  · rw [inclusion_apply_of_eq _ h, generator_apply]
    congr 1
    by_cases hr : Related i p.init q.init
    · have hr' : Related i.castSucc p q := by
        refine ⟨hr.1, fun j h₀ h₁ => ?_, hr.2.2⟩
        induction j using Fin.lastCases with
        | last => exact h
        | cast j => exact hr.2.1 j (fun e => h₀ (e ▸ rfl)) fun e => h₁ (e ▸ rfl)
      rw [entry_of_related hr, entry_of_related hr']
      rfl
    · rw [entry_of_not_related hr, entry_of_not_related]
      refine fun hr' => hr ⟨hr'.1, fun j h₀ h₁ => hr'.2.1 _ (fun e => h₀ ?_) fun e => h₁ ?_,
        hr'.2.2⟩
      · exact Fin.castSucc_injective _ e
      · exact Fin.castSucc_injective _ e
  · rw [inclusion_apply_of_ne _ h, entry_of_not_related fun hr => h (hr.2.1 _ n₁ n₂),
      Complex.ofReal_zero]

/-- A diagonal entry of the product of an element of one level and the last generator of the next
one. -/
theorem inclusion_mul_generator_apply (x : D.pathAlgebra (n + 1)) (p : D.LevelPath (n + 2)) :
    (D.inclusion (n + 1) x * D.generator n (Fin.last n)).1 p p =
      x.1 p.init p.init * (entry (Fin.last n) p p : ℂ) := by
  change ((D.inclusion (n + 1) x).1 * (D.generator n (Fin.last n)).1) p p = _
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · rw [inclusion_apply_of_eq x rfl, generator_apply]
  · intro r _ hr
    by_cases h : p.dart (Fin.last (n + 1)) = r.dart (Fin.last (n + 1))
    · rw [generator_apply, entry_of_not_related, Complex.ofReal_zero, mul_zero]
      refine fun h' => hr (eq_of_related h' (rev_injective ?_))
      rw [← h'.2.2.1, ← h'.2.2.2, Fin.succ_last, h]
    · rw [inclusion_apply_of_ne x h, zero_mul]
  · simp

/-- The Markov property: for the last generator `F` of the next level, `tr (x F) = d⁻¹ tr x`. -/
theorem markovTrace_inclusion_mul_generator (x : D.pathAlgebra (n + 1)) :
    D.markovTrace (n + 2) (D.inclusion (n + 1) x * D.generator n (Fin.last n)) =
      (D.modulus : ℂ)⁻¹ * D.markovTrace (n + 1) x := by
  have := finite_dart (D := D)
  have := fun v => Fintype.ofFinite {e : D.Dart // e.src = v}
  have hd : 0 < D.modulus := modulus_pos
  rw [markovTrace_apply, markovTrace_apply, sum_levelPath_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (s.dart (Fin.last n)).rev.src = s.last := s.dst_dart (Fin.last n)
  have h₁ : ∀ e : {e : D.Dart // e.src = s.last},
      (s.snoc e.1 e.2).dart (Fin.last n).castSucc = s.dart (Fin.last n) := fun e =>
    congrArg (fun p : D.LevelPath (n + 1) => p.dart (Fin.last n)) (init_snoc s e.1 e.2)
  rw [Finset.sum_eq_single ⟨_, hs⟩]
  · rw [inclusion_mul_generator_apply, init_snoc, entry_of_related, h₁ ⟨_, hs⟩, pathWeight,
      last_snoc, pathWeight]
    · have hz : 0 < D.weight (s.dart (Fin.last n)).src := weight_pos _
      have hl : 0 < D.weight (s.dart (Fin.last n)).dst := weight_pos _
      have h₂ : D.weight s.last = D.weight (s.dart (Fin.last n)).dst := congrArg _ hs.symm
      rw [Real.sqrt_mul_self hl.le, h₂, mul_left_comm, ← Complex.ofReal_mul, mul_comm,
        ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 2
      change D.weight (s.dart (Fin.last n)).src / _ * _ = _
      field_simp
      ring
    · refine ⟨rfl, fun _ _ _ => rfl, ?_, ?_⟩ <;>
      rw [h₁ ⟨_, hs⟩, Fin.succ_last, dart_snoc]
  · intro e _ he
    rw [inclusion_mul_generator_apply, entry_of_not_related, Complex.ofReal_zero, mul_zero,
      mul_zero]
    intro h
    refine he (Subtype.ext ?_)
    have h' := h.2.2.1
    rw [Fin.succ_last, dart_snoc, h₁] at h'
    exact h'
  · simp

end General

section Line

/-! ### The line graph -/

/-- The numbers `sin (π v / r)` form an eigenvector of the line graph. -/
theorem sum_adj_weight_subtype {r : ℕ} (v : {v : Fin r // (v : ℕ) ≠ 0}) :
    ∑ w : {v : Fin r // (v : ℕ) ≠ 0}, ((if JonesRep.Adj w.1 v.1 then 1 else 0 : ℕ) : ℝ) *
      JonesRep.weight r w.1 = 2 * Real.cos (Real.pi / r) * JonesRep.weight r v.1 := by
  rw [← JonesRep.sum_adj_weight v.2 v.1.2, ← Finset.sum_subtype {v : Fin r | (v : ℕ) ≠ 0}
    (by simp) fun w => ((if JonesRep.Adj w v.1 then 1 else 0 : ℕ) : ℝ) * JonesRep.weight r w,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : JonesRep.Adj w v.1
  · simp [h, h.1]
  · simp [h]

/-- The line graph with the vertices `1, …, r - 1` -/
noncomputable def lineDiagram (r : ℕ) (hr : 3 ≤ r) : MarkovDiagram {v : Fin r // (v : ℕ) ≠ 0} where
  adj v w := if JonesRep.Adj w.1 v.1 then 1 else 0
  adj_comm v w := by
    refine if_congr ⟨fun h => ⟨v.2, h.2.symm⟩, fun h => ⟨w.2, h.2.symm⟩⟩ rfl rfl
  side v := (v.1 : ℕ).bodd == false
  side_ne v w h := by
    have h' : JonesRep.Adj w.1 v.1 := by
      by_contra h'
      exact h (if_neg h')
    rcases h'.2 with h' | h' <;> simp [← h', Nat.bodd_succ]
  dim v := if (v.1 : ℕ) = 1 then 1 else 0
  side_of_dim_ne_zero v h := by
    have h' : (v.1 : ℕ) = 1 := by
      by_contra h'
      exact h (if_neg h')
    simp [h']
  modulus := 2 * Real.cos (Real.pi / r)
  weight v := JonesRep.weight r v.1 / JonesRep.weight r 1
  isPerronFrobenius := by
    have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
    refine ⟨?_, fun v => ?_, fun v => ?_⟩
    · have h : Real.pi / r ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by simp) hr'
      have h' : 0 < Real.pi / r := div_pos Real.pi_pos (by linarith)
      have := Real.pi_pos
      exact mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    · exact div_pos (JonesRep.weight_pos v.2 v.1.2) (JonesRep.weight_pos one_ne_zero (by omega))
    · rw [← mul_div_assoc, ← sum_adj_weight_subtype, Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ => (mul_div_assoc _ _ _).symm
  sum_dim_mul_weight := by
    have h : JonesRep.weight r 1 ≠ 0 := (JonesRep.weight_pos one_ne_zero (by omega)).ne'
    rw [Finset.sum_eq_single ⟨⟨1, by omega⟩, one_ne_zero⟩]
    · simp [h]
    · intro v _ hv
      have : (v.1 : ℕ) ≠ 1 := fun h => hv (Subtype.ext (Fin.ext h))
      simp [this]
    · simp

variable {r n ℓ : ℕ} (hr : 3 ≤ r)

variable {hr} in
/-- In the line graph two edges with the same ends are equal. -/
theorem lineDiagram_dart_ext {e f : (lineDiagram r hr).Dart} (h : e.src = f.src)
    (h' : e.dst = f.dst) : e = f := by
  obtain ⟨s, t, k⟩ := e
  obtain ⟨s', t', k'⟩ := f
  obtain rfl : s = s' := h
  obtain rfl : t = t' := h'
  have h₁ : (lineDiagram r hr).adj s t ≤ 1 := by
    change ite _ _ _ ≤ 1
    split_ifs <;> simp
  congr 1
  exact Fin.ext (by omega)

variable {hr} in
/-- At most one edge leads from `⋆` to a vertex. -/
theorem lineDiagram_first_ext {a b : Σ v, Fin ((lineDiagram r hr).dim v)} (h : a.1 = b.1) :
    a = b := by
  obtain ⟨v, k⟩ := a
  obtain ⟨w, l⟩ := b
  obtain rfl : v = w := h
  have h₁ : (lineDiagram r hr).dim v ≤ 1 := by
    change ite _ _ _ ≤ 1
    split_ifs <;> simp
  congr 1
  exact Fin.ext (by omega)

/-- A walk from the vertex `1`, as a path of the line graph. -/
noncomputable def ofWalk (p : JonesRep.Path r n ℓ) : (lineDiagram r hr).LevelPath n where
  first := ⟨⟨p.1 0, p.val_ne_zero 0⟩, ⟨0, one_pos.trans_eq (if_pos p.2.1).symm⟩⟩
  vertex j := ⟨p.1 j, p.val_ne_zero j⟩
  dart i := ⟨⟨p.1 i.castSucc, p.val_ne_zero _⟩, ⟨p.1 i.succ, p.val_ne_zero _⟩,
    ⟨0, one_pos.trans_eq (if_pos (p.adj_succ i.2)).symm⟩⟩
  vertex_zero := rfl
  src_dart _ := rfl
  dst_dart _ := rfl

/-- The paths of level `n` are the walks of `n` steps from the vertex `1`. -/
theorem ofWalk_bijective :
    Function.Bijective fun p : Σ ℓ, JonesRep.Path r n ℓ => ofWalk hr p.2 := by
  constructor
  · rintro ⟨ℓ, p⟩ ⟨ℓ', q⟩ h
    have hv : p.1 = q.1 := funext fun j =>
      congrArg (fun x : (lineDiagram r hr).LevelPath n => (x.vertex j).1) h
    obtain rfl : ℓ = ℓ' := by rw [← p.2.2.1, ← q.2.2.1, hv]
    exact congrArg _ (Subtype.ext hv)
  · intro x
    have h₀ : ((x.vertex 0).1 : ℕ) = 1 := by
      by_contra h
      rw [x.vertex_zero] at h
      exact (x.first.2.pos.trans_eq (if_neg h)).false
    have h₁ : ∀ j : Fin n, ((x.vertex j.castSucc).1 : ℕ) + 1 = (x.vertex j.succ).1 ∨
        ((x.vertex j.succ).1 : ℕ) + 1 = (x.vertex j.castSucc).1 := by
      intro j
      rw [← x.src_dart, ← x.dst_dart]
      by_contra h
      exact ((x.dart j).index.pos.trans_eq (if_neg fun h' => h h'.2.symm)).false
    refine ⟨⟨_, ⟨fun j => (x.vertex j).1, h₀, rfl, fun j => (x.vertex j).2, h₁⟩⟩, ?_⟩
    refine LevelPath.ext_dart ?_ fun i => lineDiagram_dart_ext ?_ ?_
    · exact lineDiagram_first_ext x.vertex_zero
    · exact (x.src_dart i).symm
    · exact (x.dst_dart i).symm

/-- A walk of `n` steps from `1` to `ℓ` has the weight `λ_ℓ / (d ^ n λ_1)`, where
`d = 2 cos (π / r)` and `λ_ℓ = sin (π ℓ / r)`. -/
theorem pathWeight_ofWalk (p : JonesRep.Path r n ℓ) :
    pathWeight (ofWalk hr p) =
      JonesRep.weight r ℓ / ((2 * Real.cos (Real.pi / r)) ^ n * JonesRep.weight r 1) := by
  change JonesRep.weight r (p.1 (Fin.last n)) / JonesRep.weight r 1 /
    (2 * Real.cos (Real.pi / r)) ^ n = _
  rw [p.2.2.1, div_div, mul_comm (JonesRep.weight r 1)]

/-- Two walks are related at the step `i` when they agree away from the position `i + 1` and are
at one vertex at the positions `i` and `i + 2`. -/
theorem related_ofWalk (i : Fin (n + 1)) (p q : JonesRep.Path r (n + 2) ℓ) :
    LevelPath.Related i (ofWalk hr p) (ofWalk hr q) ↔
      (∀ j : Fin (n + 3), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) ∧ q.vertex i = q.vertex (i + 2) := by
  have hi : q.vertex i = q.1 i.castSucc.castSucc := q.vertex_eq (by omega)
  have hi' : q.vertex (i + 2) = q.1 i.succ.succ := q.vertex_eq (by omega)
  rw [hi, hi']
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · exact congrArg Subtype.val (h.vertex_eq fun e => hj (by simp [e]))
    · exact (congrArg (fun e : (lineDiagram r hr).Dart => (e.dst.1 : ℕ)) h.2.2.2).symm
  · rintro ⟨h, h'⟩
    have h₀ : ∀ j : Fin (n + 3), (j : ℕ) ≠ i + 1 →
        (ofWalk hr p).vertex j = (ofWalk hr q).vertex j :=
      fun j hj => Subtype.ext (h j hj)
    have hq : (ofWalk hr q).vertex i.castSucc.castSucc = (ofWalk hr q).vertex i.succ.succ :=
      Subtype.ext (Fin.ext h')
    have hp : (ofWalk hr p).vertex i.castSucc.castSucc = (ofWalk hr p).vertex i.succ.succ := by
      rw [h₀ _ (by simp), h₀ _ (by simp), hq]
    refine ⟨lineDiagram_first_ext (h₀ 0 (by simp)), fun j hj₀ hj₁ => lineDiagram_dart_ext ?_ ?_,
      lineDiagram_dart_ext rfl hp.symm, lineDiagram_dart_ext rfl hq.symm⟩
    · exact h₀ j.castSucc fun e => hj₁ (Fin.ext (by simpa using e))
    · exact h₀ j.succ fun e => hj₀ (Fin.ext (by simpa using e))

/-- For the line graph the generators are the matrices of the path model of Aharonov, Jones and
Landau. -/
theorem generator_ofWalk (i : Fin (n + 1)) (p q : JonesRep.Path r (n + 2) ℓ) :
    ((lineDiagram r hr).generator n i).1 (ofWalk hr p) (ofWalk hr q) =
      (JonesRep.tl r (n + 2) ℓ i p q : ℂ) := by
  by_cases h : LevelPath.Related i (ofWalk hr p) (ofWalk hr q)
  · refine (if_pos h).trans (congrArg _ ?_)
    have h' := (related_ofWalk hr i p q).1 h
    have hi : q.vertex i = p.1 i.castSucc.castSucc :=
      (q.vertex_eq (by omega)).trans (congrArg Fin.val (h'.1 i.castSucc.castSucc (by simp)).symm)
    have hp : p.vertex (i + 1) = p.1 i.castSucc.succ := p.vertex_eq (by omega)
    have hq : q.vertex (i + 1) = q.1 i.castSucc.succ := q.vertex_eq (by omega)
    rw [JonesRep.tl, if_pos h', hi, hp, hq]
    have h₁ : 0 < JonesRep.weight r 1 := JonesRep.weight_pos one_ne_zero (by omega)
    change √(JonesRep.weight r (p.1 i.castSucc.succ) / JonesRep.weight r 1 *
      (JonesRep.weight r (q.1 i.castSucc.succ) / JonesRep.weight r 1)) /
        (JonesRep.weight r (p.1 i.castSucc.castSucc) / JonesRep.weight r 1) = _
    rw [div_mul_div_comm, Real.sqrt_div' _ (mul_self_nonneg _), Real.sqrt_mul_self h₁.le,
      div_div_div_cancel_right₀ h₁.ne']
  · refine (if_neg h).trans ?_
    rw [JonesRep.tl, if_neg fun h' => h ((related_ofWalk hr i p q).2 h'), Complex.ofReal_zero]

end Line

section StringAlgebra

open Published.PathAlgebra

variable {V : Type*} [Fintype V] {D : MarkovDiagram V} {b : V} {n : ℕ}

/-- The graph of a diagram, with a chosen vertex `b`. -/
def pointedGraph (D : MarkovDiagram V) (b : V) : PointedGraph V where
  adj := D.adj
  adj_comm := D.adj_comm
  base := b

/-- The path of a level which begins with the edge `i` from `⋆` to `b` and goes on along a given
path of edges from `b`. -/
def ofEdgePath (i : Fin (D.dim b)) :
    ∀ (n : ℕ) (w : V), EdgePath (pointedGraph D b) n w → {p : D.LevelPath n // p.last = w}
  | 0, _, x => ⟨⟨⟨b, i⟩, fun _ => b, Fin.elim0, rfl, fun j => j.elim0, fun j => j.elim0⟩, x.2.symm⟩
  | n + 1, w, ⟨⟨u, k⟩, q⟩ =>
    ⟨(ofEdgePath i n u q).1.snoc ⟨u, w, k⟩ (ofEdgePath i n u q).2.symm, last_snoc _ _ _⟩

/-- If there is only one edge from `⋆`, then every path of a level arises from exactly one path of
edges. -/
theorem ofEdgePath_bijective (i : Fin (D.dim b)) (h : ∀ a : Σ v : V, Fin (D.dim v), a = ⟨b, i⟩) :
    ∀ (n : ℕ) (w : V), Function.Bijective (ofEdgePath i n w)
  | 0, w => by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ -
      rfl
    · rintro ⟨p, rfl⟩
      have hp : p.first = ⟨b, i⟩ := h _
      refine ⟨⟨PUnit.unit, ?_⟩, Subtype.ext (LevelPath.ext_dart hp.symm fun j => j.elim0)⟩
      change p.vertex 0 = b
      rw [p.vertex_zero, hp]
  | n + 1, w => by
    constructor
    · rintro ⟨⟨u, k⟩, q⟩ ⟨⟨u', k'⟩, q'⟩ hq
      have hq := congrArg Subtype.val hq
      have h1 := congrArg (fun p => p.dart (Fin.last n)) hq
      have h2 := congrArg LevelPath.init hq
      simp only [ofEdgePath, dart_snoc, init_snoc] at h1 h2
      cases h1
      rw [(ofEdgePath_bijective i h n u).1 (Subtype.ext h2)]
    · rintro ⟨p, hp⟩
      obtain ⟨s, ⟨u, v, k⟩, he, rfl⟩ : ∃ s e he, p = LevelPath.snoc s e he :=
        ⟨_, _, _, (snoc_init p).symm⟩
      obtain rfl : v = w := (last_snoc s _ he).symm.trans hp
      obtain ⟨q, hq⟩ := (ofEdgePath_bijective i h n u).2 ⟨s, he.symm⟩
      refine ⟨⟨⟨u, k⟩, q⟩, Subtype.ext ?_⟩
      simp only [ofEdgePath, hq]

/-- If there is only one edge from `⋆`, then the paths of a level are the paths of edges from its
end. -/
noncomputable def pathEquiv (i : Fin (D.dim b)) (h : ∀ a : Σ v : V, Fin (D.dim v), a = ⟨b, i⟩)
    (n : ℕ) : (Σ w : V, EdgePath (pointedGraph D b) n w) ≃ D.LevelPath n :=
  Equiv.ofBijective (fun q => (ofEdgePath i n q.1 q.2).1)
    ⟨by
      rintro ⟨w, q⟩ ⟨w', q'⟩ hq
      obtain rfl : w = w' := by
        rw [← (ofEdgePath i n w q).2, ← (ofEdgePath i n w' q').2]
        exact congrArg LevelPath.last hq
      exact congrArg _ ((ofEdgePath_bijective i h n w).1 (Subtype.ext hq)),
    fun p => by
      obtain ⟨q, hq⟩ := (ofEdgePath_bijective i h n p.last).2 ⟨p, rfl⟩
      exact ⟨⟨p.last, q⟩, congrArg Subtype.val hq⟩⟩

variable [DecidableEq V]

/-- The matrices of an element of the path algebra at the ends of the paths. -/
noncomputable def toStringAlgebra (i : Fin (D.dim b))
    (h : ∀ a : Σ v : V, Fin (D.dim v), a = ⟨b, i⟩) (n : ℕ) :
    D.pathAlgebra n →⋆ₐ[ℂ] StringAlgebra (pointedGraph D b) n where
  toFun x w := Matrix.of fun q q' => x.1 (pathEquiv i h n ⟨w, q⟩) (pathEquiv i h n ⟨w, q'⟩)
  map_one' := by
    ext w q q'
    change (1 : Matrix (D.LevelPath n) (D.LevelPath n) ℂ) _ _ = (1 : Matrix _ _ ℂ) q q'
    simp [Matrix.one_apply]
  map_mul' x y := by
    ext w q q'
    change (x.1 * y.1) _ _ =
      ((Matrix.of fun q q' => _) * Matrix.of fun q q' => _ : Matrix _ _ ℂ) q q'
    rw [Matrix.mul_apply, Matrix.mul_apply, ← (pathEquiv i h n).sum_comp, Fintype.sum_sigma,
      Finset.sum_eq_single w]
    · rfl
    · intro v _ hv
      refine Finset.sum_eq_zero fun r _ => ?_
      have h0 : x.1 (pathEquiv i h n ⟨w, q⟩) (pathEquiv i h n ⟨v, r⟩) = 0 :=
        x.2 _ _ fun h' => hv ?_
      · rw [h0, zero_mul]
      · exact ((ofEdgePath i n v r).2.symm.trans h'.symm).trans (ofEdgePath i n w q).2
    · simp
  map_zero' := rfl
  map_add' x y := rfl
  commutes' c := by
    ext w q q'
    change algebraMap ℂ (Matrix (D.LevelPath n) (D.LevelPath n) ℂ) c _ _ =
      algebraMap ℂ (Matrix _ _ ℂ) c q q'
    simp [Matrix.algebraMap_matrix_apply]
  map_star' x := rfl

/-- No entry is lost. -/
theorem toStringAlgebra_bijective (i : Fin (D.dim b))
    (h : ∀ a : Σ v : V, Fin (D.dim v), a = ⟨b, i⟩) (n : ℕ) :
    Function.Bijective (toStringAlgebra i h n) := by
  have hlast : ∀ q, (pathEquiv i h n q).last = q.1 := fun q => (ofEdgePath i n q.1 q.2).2
  constructor
  · intro x y hxy
    refine Subtype.ext (Matrix.ext fun p q => ?_)
    obtain ⟨⟨v, p⟩, rfl⟩ := (pathEquiv i h n).surjective p
    obtain ⟨⟨w, q⟩, rfl⟩ := (pathEquiv i h n).surjective q
    by_cases hvw : v = w
    · subst hvw
      exact congrFun (congrFun (congrFun hxy v) p) q
    · have hne : (pathEquiv i h n ⟨v, p⟩).last ≠ (pathEquiv i h n ⟨w, q⟩).last := by
        rwa [hlast, hlast]
      rw [x.2 _ _ hne, y.2 _ _ hne]
  · intro y
    have hy : ∀ p q : D.LevelPath n, p.last ≠ q.last → (Matrix.blockDiagonal' y).submatrix
        (pathEquiv i h n).symm (pathEquiv i h n).symm p q = 0 := by
      intro p q hpq
      rw [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply, dif_neg]
      rwa [← hlast, ← hlast, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine ⟨⟨_, hy⟩, ?_⟩
    ext w p q
    change (Matrix.blockDiagonal' y).submatrix (pathEquiv i h n).symm (pathEquiv i h n).symm _ _ = _
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Matrix.blockDiagonal'_apply_eq]

/-- The path algebras with one edge from `⋆`, which leads to the vertex `b`, are the string algebras
of the graph with the base vertex `b`, with the same inclusions. -/
theorem exists_starAlgEquiv_stringAlgebra (i : Fin (D.dim b))
    (h : ∀ a : Σ v : V, Fin (D.dim v), a = ⟨b, i⟩) :
    ∃ φ : ∀ n, D.pathAlgebra n ≃⋆ₐ[ℂ] StringAlgebra (pointedGraph D b) n, ∀ n x,
      φ (n + 1) (D.inclusion n x) = StringAlgebra.incl (pointedGraph D b) n (φ n x) := by
  refine ⟨fun n => StarAlgEquiv.ofBijective _ (toStringAlgebra_bijective i h n), fun n x => ?_⟩
  ext w ⟨⟨u, k⟩, q⟩ ⟨⟨u', k'⟩, q'⟩
  change (D.inclusion n x).1 ((ofEdgePath i n u q).1.snoc ⟨u, w, k⟩ (ofEdgePath i n u q).2.symm)
      ((ofEdgePath i n u' q').1.snoc ⟨u', w, k'⟩ (ofEdgePath i n u' q').2.symm) =
    Matrix.blockDiagonal' (fun e : Σ v : V, Fin (D.adj v w) => toStringAlgebra i h n x e.1)
      ⟨⟨u, k⟩, q⟩ ⟨⟨u', k'⟩, q'⟩
  by_cases huk : (⟨u, k⟩ : Σ v : V, Fin (D.adj v w)) = ⟨u', k'⟩
  · cases huk
    rw [Matrix.blockDiagonal'_apply_eq, inclusion_apply_of_eq, init_snoc, init_snoc]
    · rfl
    · rw [dart_snoc, dart_snoc]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ huk, inclusion_apply_of_ne]
    rw [dart_snoc, dart_snoc]
    rintro ⟨⟩
    exact huk rfl

end StringAlgebra

end PathAlgebraSanity

end Published.Subfactor
