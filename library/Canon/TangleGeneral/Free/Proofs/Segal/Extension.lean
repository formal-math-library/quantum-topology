import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Extension
import Canon.TangleGeneral.Free.Proofs.Segal.Blend
import Canon.TangleGeneral.Free.Proofs.Segal.Glue

/-!
# Changing the last interval of a continuous family of labelled members

Let a normal family of members have as its last interval in a direction the pullback of a family
`Q` along a map `α` of parameters.  Finitely many small blends, each on a band of times below the
narrowed last interval, change the narrowed family into one whose last interval is the narrowed
pullback along another map `β`, and keep it where the two maps agree.

## Main results

* `TangleGeneral.Segal.exists_extension`: **the change of the last interval.**
-/

open Set Canon.Bordism HigherBord
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (labelModel regridLabels label_regridLabels_of_mem)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Segal

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K₀ : Fin (k + n) → ℕ}

/-- The left end of a standard interval, pulled in by a fourth. -/
private abbrev innerLo (q e : ℕ) : ℝ :=
  3 / 4 * (((2 * e : ℕ) : ℝ) / ((2 * q : ℕ) + 1)) +
    1 / 4 * (((2 * e + 1 : ℕ) : ℝ) / ((2 * q : ℕ) + 1))

/-- The right end of a standard interval, pulled in by a fourth. -/
private abbrev innerHi (q e : ℕ) : ℝ :=
  3 / 4 * (((2 * e + 1 : ℕ) : ℝ) / ((2 * q : ℕ) + 1)) +
    1 / 4 * (((2 * e : ℕ) : ℝ) / ((2 * q : ℕ) + 1))

/-- The pulled in standard intervals lie inside the standard ones, are increasing and have
positive lengths. -/
private theorem inner_spec (q : ℕ) :
    (∀ e : ℕ, ((2 * e : ℕ) : ℝ) / ((2 * q : ℕ) + 1) < innerLo q e ∧ innerLo q e < innerHi q e ∧
      innerHi q e < ((2 * e + 1 : ℕ) : ℝ) / ((2 * q : ℕ) + 1)) ∧
      Monotone (innerLo q) ∧ Monotone (innerHi q) := by
  have h : (0 : ℝ) < ((2 * q : ℕ) : ℝ) + 1 := by positivity
  refine ⟨fun e ↦ ?_, fun e e' he ↦ ?_, fun e e' he ↦ ?_⟩
  · have h' : ((2 * e : ℕ) : ℝ) / ((2 * q : ℕ) + 1) < ((2 * e + 1 : ℕ) : ℝ) / ((2 * q : ℕ) + 1) :=
      div_lt_div_of_pos_right (by push_cast; linarith) h
    simp only [innerLo, innerHi]
    exact ⟨by linarith, by linarith, by linarith⟩
  all_goals simp only [innerLo, innerHi]; gcongr

/-- The left ends of the intervals of a step: the pulled in standard ones, and `1 / 16` in the
direction `i`. -/
private abbrev stepLo (K₀ : Fin (k + n) → ℕ) (i j : Fin (k + n)) (t : Fin (K₀ j + 1)) : ℝ :=
  if j = i then 1 / 16 else innerLo (K₀ j) t

/-- The right ends of the intervals of a step: the pulled in standard ones, and `15 / 16` in the
direction `i`. -/
private abbrev stepHi (K₀ : Fin (k + n) → ℕ) (i j : Fin (k + n)) (t : Fin (K₀ j + 1)) : ℝ :=
  if j = i then 15 / 16 else innerHi (K₀ j) t

/-- The intervals of a step have positive lengths and are increasing. -/
private theorem step_spec (K₀ : Fin (k + n) → ℕ) (i : Fin (k + n)) :
    (∀ j t, stepLo K₀ i j t < stepHi K₀ i j t) ∧ (∀ j, Monotone (stepLo K₀ i j)) ∧
      ∀ j, Monotone (stepHi K₀ i j) := by
  refine ⟨fun j t ↦ ?_, fun j x y h ↦ ?_, fun j x y h ↦ ?_⟩ <;> by_cases hj : j = i <;>
    simp only [stepLo, stepHi, hj, if_true, if_false, le_refl]
  · norm_num
  · exact ((inner_spec _).1 _).2.1
  · exact (inner_spec _).2.1 h
  · exact (inner_spec _).2.2 h

variable {P : Type} [TopologicalSpace P] {i : Fin (k + n)}
  {g : ∀ j, Fin (K₀ j + 1) →o Fin (K j + 1)}

/-- The intervals of a step lie strictly inside normal intervals. -/
private theorem step_mem_of_isNormalAt (hi : K₀ i = 0) {μ : FamilyMember (k + n) 1 K₀}
    (hμ : IsNormalAt i 0 μ) (j : Fin (k + n)) (t : Fin (K₀ j + 1)) :
    μ.lo j t < stepLo K₀ i j t ∧ stepHi K₀ i j t < μ.hi j t := by
  by_cases hj : j = i
  · subst hj
    have ht : t = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    simp only [stepLo, stepHi, if_pos, ht, hμ.2.1, hμ.2.2]
    norm_num
  · simp only [stepLo, stepHi, if_neg hj, (hμ.1 j hj t).1, (hμ.1 j hj t).2]
    exact ⟨((inner_spec _).1 _).1, ((inner_spec _).1 _).2.2⟩

/-- The intervals of a member pulled in by a fourth. -/
private theorem base_narrow_one (μ : TangMember π K) (j : Fin (k + n)) (e : Fin (K j + 1)) :
    (narrow 1 μ).base.lo j e = 3 / 4 * μ.base.lo j e + 1 / 4 * μ.base.hi j e ∧
      (narrow 1 μ).base.hi j e = 3 / 4 * μ.base.hi j e + 1 / 4 * μ.base.lo j e := by
  simp [narrow, regridLabels, regridMember]
  norm_num

/-- Normal intervals pulled in by a fourth. -/
private theorem base_narrow_one_of_isNormalAt {t : Fin (K i + 1)} {μ : TangMember π K}
    (hμ : IsNormalAt i t μ.base) :
    (∀ j, j ≠ i → ∀ e, (narrow 1 μ).base.lo j e = innerLo (K j) e ∧
      (narrow 1 μ).base.hi j e = innerHi (K j) e) ∧
      (narrow 1 μ).base.lo i t = 1 / 4 ∧ (narrow 1 μ).base.hi i t = 3 / 4 := by
  refine ⟨fun j hj e ↦ ?_, ?_, ?_⟩
  · simp only [(base_narrow_one μ j e).1, (base_narrow_one μ j e).2, (hμ.1 j hj e).1,
      (hμ.1 j hj e).2, innerLo, innerHi, and_self]
  all_goals simp only [(base_narrow_one μ i t).1, (base_narrow_one μ i t).2, hμ.2.1, hμ.2.2]
  all_goals norm_num

/-- A point of a narrowed member inside the intervals of a step has the label of the selected
interval. -/
private theorem label_narrow_eq_of_select_eq (hi : K₀ i = 0) {μ : TangMember π K}
    {ν : TangMember π K₀} (hν : IsNormalAt i 0 ν.base) (h : (labelModel π).select g μ = ν)
    {e : Canon.Bordism.Ambient (k + n)}
    (he : e ∈ timesInside (narrow 1 μ).base.lo (narrow 1 μ).base.hi)
    (he' : e ∈ timesInside (stepLo K₀ i) (stepHi K₀ i)) :
    (narrow 1 μ).label e = ν.label e := by
  subst h
  exact (label_regridLabels_of_mem _ he).trans (label_regridLabels_of_mem _ fun j ↦
    ⟨(step_mem_of_isNormalAt hi hν j 0).1.trans (he' j).1,
      (he' j).2.trans (step_mem_of_isNormalAt hi hν j (Fin.last _)).2⟩).symm

/-- The times above `1 / 16` in the box of a grid, which is narrowed normal beside the last
interval of the direction `i`, lie inside the intervals of a step. -/
private theorem mem_stepBox (hg : ∀ j, j ≠ i → K₀ j = K j ∧ ∀ x, (g j x : ℕ) = x)
    {J : ParamGrid K P}
    (hJj : ∀ s j, j ≠ i → ∀ t,
      J.lo j (g j t) s = stepLo K₀ i j t ∧ J.hi j (g j t) s = stepHi K₀ i j t)
    (hJi : ∀ s, J.hi i (Fin.last _) s = 3 / 4) {q : (Fin (k + n) → ℝ) × P} (hq : q ∈ J.box)
    {c : ℝ} (hc : 1 / 16 ≤ c) (hcq : c < q.1 i) (j : Fin (k + n)) :
    q.1 j ∈ Ioo (stepLo K₀ i j 0) (stepHi K₀ i j (Fin.last _)) := by
  by_cases hj : j = i
  · subst hj
    simp only [stepLo, stepHi, if_pos]
    exact ⟨hc.trans_lt hcq, ((hq j).2.trans_eq (hJi q.2)).trans (by norm_num)⟩
  · rw [← (hJj q.2 j hj 0).1, ← (hJj q.2 j hj _).2,
      show g j 0 = 0 from Fin.ext ((hg j hj).2 0),
      show g j (Fin.last _) = Fin.last _ from Fin.ext (((hg j hj).2 _).trans (hg j hj).1)]
    exact hq j

/-- Above a level at least `1 / 16` such a grid lies inside a family on the intervals of a step. -/
private theorem refinesOn_step (hg : ∀ j, j ≠ i → K₀ j = K j ∧ ∀ x, (g j x : ℕ) = x)
    {J : ParamGrid K P}
    (hJj : ∀ s j, j ≠ i → ∀ t,
      J.lo j (g j t) s = stepLo K₀ i j t ∧ J.hi j (g j t) s = stepHi K₀ i j t)
    (hJi : ∀ s, J.hi i (Fin.last _) s = 3 / 4) {G : P → TangMember π K₀}
    (hGI : ∀ s, (G s).base.lo = stepLo K₀ i ∧ (G s).base.hi = stepHi K₀ i) {c : ℝ}
    (hc : 1 / 16 ≤ c) : RefinesOn J G {q | c < q.1 i} := fun q hq hV ↦ by
  rw [(hGI q.2).1, (hGI q.2).2]
  refine ⟨mem_stepBox hg hJj hJi hq hc hV, fun j t ht ↦ ?_⟩
  by_cases hj : j = i
  · subst hj
    refine ⟨0, ?_, ?_⟩
    · simp only [stepLo, if_pos]
      exact hc.trans (le_of_lt hV)
    · simp only [stepHi, if_pos]
      exact ((hq j).2.trans_eq (hJi q.2)).le.trans (by norm_num)
  · have hlt : (t : ℕ) < K₀ j + 1 := by rw [(hg j hj).1]; exact t.isLt
    refine ⟨⟨t, hlt⟩, ?_⟩
    rw [← (hJj q.2 j hj ⟨t, hlt⟩).1, ← (hJj q.2 j hj ⟨t, hlt⟩).2,
      show g j ⟨t, hlt⟩ = t from Fin.ext ((hg j hj).2 _)]
    exact ht

/-- **One step.**  A family which has the labels of `Q ∘ γ` above `c` changes into one with those
of `Q ∘ γ'` above `c + 2 d`, by gluing a blend of the two on a band, and keeps its labels where
the two maps agree. -/
private theorem exists_step {B : Type} {Q : B → TangMember π K₀}
    (hg : ∀ j, j ≠ i → K₀ j = K j ∧ ∀ x, (g j x : ℕ) = x) {J : ParamGrid K P}
    (hJj : ∀ s j, j ≠ i → ∀ t,
      J.lo j (g j t) s = stepLo K₀ i j t ∧ J.hi j (g j t) s = stepHi K₀ i j t)
    (hJi : ∀ s, J.hi i (Fin.last _) s = 3 / 4) {x : P → TangMember π K}
    {G : P → TangMember π K₀} (hx : IsTangFamily x) (hG : IsTangFamily G)
    (hxI : ∀ s, (x s).base.lo = (J.lo · · s) ∧ (x s).base.hi = (J.hi · · s))
    (hGI : ∀ s, (G s).base.lo = stepLo K₀ i ∧ (G s).base.hi = stepHi K₀ i) {γ γ' : P → B}
    {c d : ℝ} (hc : 1 / 16 ≤ c) (hd : 0 < d)
    (hxQ : ∀ s e, (e.2, s) ∈ J.box → c < e.2 i → (x s).label e = (Q (γ s)).label e)
    (hGQ : ∀ s q e, e ∈ timesInside (stepLo K₀ i) (stepHi K₀ i) →
      ((Real.smoothTransition ((e.2 i - (c + d)) / d) = 0 ∧ q = γ s) ∨
          (Real.smoothTransition ((e.2 i - (c + d)) / d) = 1 ∧ q = γ' s) ∨
            (γ s = γ' s ∧ q = γ s)) → (G s).label e = (Q q).label e) :
    ∃ z : P → TangMember π K, IsTangFamily z ∧
      (∀ s, (z s).base.lo = (J.lo · · s) ∧ (z s).base.hi = (J.hi · · s)) ∧
      (∀ s e, (e.2, s) ∈ J.box → c + 2 * d < e.2 i → (z s).label e = (Q (γ' s)).label e) ∧
      ∀ s e, (e.2, s) ∈ J.box → γ s = γ' s → (z s).label e = (x s).label e := by
  obtain ⟨z, hz, hzI, hzU, hzV⟩ := exists_of_cover hx hG J
    (U := {q | q.1 i < c + d}) (V := {q | c < q.1 i})
    (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt continuous_const (by fun_prop))
    (fun q _ ↦ (lt_or_ge (q.1 i) (c + d)).imp id fun h ↦ lt_of_lt_of_le (by linarith) h)
    (fun q hq _ ↦ by
      rw [(hxI q.2).1, (hxI q.2).2]
      exact ⟨hq, fun j t ht ↦ ⟨t, ht⟩⟩)
    (refinesOn_step hg hJj hJi hGI hc)
    fun s e he hU hV ↦ (hxQ s e he hV).trans (hGQ s _ e (mem_stepBox hg hJj hJi he hc hV)
      (Or.inl ⟨Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_of_lt hU)) hd.le), rfl⟩)).symm
  refine ⟨z, hz, hzI, fun s e he hlt ↦ ?_, fun s e he heq ↦ ?_⟩
  · have hV : c < e.2 i := by linarith
    refine (hzV s e he hV).trans
      (hGQ s _ e (mem_stepBox hg hJj hJi he hc hV) (Or.inr (Or.inl ⟨?_, rfl⟩)))
    exact Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))
  · rcases lt_or_ge (e.2 i) (c + d) with h | h
    · exact hzU s e he h
    · have hV : c < e.2 i := lt_of_lt_of_le (by linarith) h
      exact (hzV s e he hV).trans ((hGQ s _ e (mem_stepBox hg hJj hJi he hc hV)
        (Or.inr (Or.inr ⟨heq, rfl⟩))).trans (hxQ s e he hV).symm)

/-- A member with narrowed normal intervals, whose labels above `c` are those of a normal member
`ν`, selects the narrowed `ν` as its last interval. -/
private theorem select_eq_narrow_one {P' : Type} [TopologicalSpace P']
    (hi : K₀ i = 0) (hlast : ∀ x, g i x = Fin.last (K i)) {J : ParamGrid K P}
    (hJj : ∀ s j, j ≠ i → ∀ t,
      J.lo j (g j t) s = stepLo K₀ i j t ∧ J.hi j (g j t) s = stepHi K₀ i j t)
    (hJi : ∀ s, J.lo i (Fin.last _) s = 1 / 4 ∧ J.hi i (Fin.last _) s = 3 / 4)
    {x : P → TangMember π K} (hx : IsTangFamily x) {ν : P' → TangMember π K₀}
    (hν : IsTangFamily ν) (s : P) (s' : P') (hνn : IsNormalAt i 0 (ν s').base)
    (hxI : (x s).base.lo = (J.lo · · s) ∧ (x s).base.hi = (J.hi · · s)) {c : ℝ} (hc : c < 1 / 4)
    (hxν : ∀ e, (e.2, s) ∈ J.box → c < e.2 i → (x s).label e = (ν s').label e) :
    (labelModel π).select g (x s) = narrow 1 (ν s') := by
  obtain ⟨hother, hlo, hhi⟩ := base_narrow_one_of_isNormalAt hνn
  have hsame : ∀ j t, J.lo j (g j t) s = (narrow 1 (ν s')).base.lo j t ∧
      J.hi j (g j t) s = (narrow 1 (ν s')).base.hi j t := fun j t ↦ by
    by_cases hj : j = i
    · subst hj
      rw [show t = 0 from Fin.ext (by simp only [Fin.val_zero]; omega), hlast, (hJi s).1,
        (hJi s).2, hlo, hhi]
      exact ⟨rfl, rfl⟩
    · simp only [(hJj s j hj t).1, (hJj s j hj t).2, stepLo, stepHi, if_neg hj,
        (hother j hj t).1, (hother j hj t).2, and_self]
  refine eq_of_label_eq (CutModel.isFamily_select (M := labelModel π) hx g)
    (by simpa using! isTangFamily_narrow hν (ContinuousMap.const _ 1) :
      IsTangFamily fun s ↦ narrow 1 (ν s))
    (funext₂ fun j t ↦ (congrFun₂ hxI.1 j (g j t)).trans (hsame j t).1)
    (funext₂ fun j t ↦ (congrFun₂ hxI.2 j (g j t)).trans (hsame j t).2) fun e he ↦ ?_
  have he' : ∀ j, e.2 j ∈ Ioo (J.lo j (g j 0) s) (J.hi j (g j (Fin.last _)) s) := fun j ↦ by
    have h := he j
    change e.2 j ∈ Ioo ((x s).base.lo j (g j 0)) ((x s).base.hi j (g j _)) at h
    rwa [hxI.1, hxI.2] at h
  have heJ : (e.2, s) ∈ J.box := fun j ↦
    ⟨(J.monotone_lo j s (Fin.zero_le _)).trans_lt (he' j).1,
      (he' j).2.trans_le (J.monotone_hi j s (Fin.le_last _))⟩
  have hlt : c < e.2 i := by
    have h := (he' i).1
    rw [hlast, (hJi s).1] at h
    exact hc.trans h
  refine (label_regridLabels_of_mem _ he).trans ((hxν e heJ hlt).trans ?_)
  refine (label_regridLabels_of_mem _ fun j ↦ ?_).symm
  have h := he' j
  rw [(hsame j 0).1, (hsame j _).2] at h
  exact h

/-- The grid of a family with normal intervals at the last one of the direction `i`, narrowed:
it is a step beside that interval, which becomes `[1 / 4, 3 / 4]`. -/
private theorem exists_narrowGrid (hg : ∀ j, j ≠ i → K₀ j = K j ∧ ∀ x, (g j x : ℕ) = x)
    {M : P → TangMember π K} (hM : IsTangFamily M)
    (hMn : ∀ s, IsNormalAt i (Fin.last (K i)) (M s).base) :
    ∃ J : ParamGrid K P, IsTangFamily (fun s ↦ narrow 1 (M s)) ∧
      (∀ s, (narrow 1 (M s)).base.lo = (J.lo · · s) ∧ (narrow 1 (M s)).base.hi = (J.hi · · s)) ∧
      (∀ s j, j ≠ i → ∀ t,
        J.lo j (g j t) s = stepLo K₀ i j t ∧ J.hi j (g j t) s = stepHi K₀ i j t) ∧
      ∀ s, J.lo i (Fin.last _) s = 1 / 4 ∧ J.hi i (Fin.last _) s = 3 / 4 := by
  have hM₀ : IsTangFamily fun s ↦ narrow 1 (M s) := by
    simpa using! isTangFamily_narrow hM (ContinuousMap.const _ 1)
  obtain ⟨F, hF⟩ := hM₀.isMemberFamily
  have hI : ∀ s, (narrow 1 (M s)).base.lo = (F.grid.lo · · s) ∧
      (narrow 1 (M s)).base.hi = (F.grid.hi · · s) := fun s ↦
    ⟨(congrArg FamilyMember.lo (congrFun hF s)).symm,
      (congrArg FamilyMember.hi (congrFun hF s)).symm⟩
  refine ⟨F.grid, hM₀, hI, fun s j hj t ↦ ?_, fun s ↦
    ⟨(congrFun₂ (hI s).1 i _).symm.trans (base_narrow_one_of_isNormalAt (hMn s)).2.1,
      (congrFun₂ (hI s).2 i _).symm.trans (base_narrow_one_of_isNormalAt (hMn s)).2.2⟩⟩
  simp only [stepLo, stepHi, if_neg hj, ← congrFun₂ (hI s).1 j, ← congrFun₂ (hI s).2 j,
    ((base_narrow_one_of_isNormalAt (hMn s)).1 j hj _).1,
    ((base_narrow_one_of_isNormalAt (hMn s)).1 j hj _).2, (hg j hj).1, (hg j hj).2 t, and_self]

/-- **A family whose last interval in a direction is the pullback along `α` changes into one on the
narrowed intervals whose last interval is the narrowed pullback along `β`**, with the narrowed
members at the parameters where `α` and `β` agree. -/
theorem exists_extension {a b : ℕ} (i : Fin (k + n))
    (g : ∀ j, Fin (K₀ j + 1) →o Fin (K j + 1))
    (hg : ∀ j, j ≠ i → K₀ j = K j ∧ ∀ x, (g j x : ℕ) = x) (hi : K₀ i = 0)
    (hlast : ∀ x, g i x = Fin.last (K i))
    {Q : Canon.TopologicalSimplex b → TangMember π K₀}
    {M : Canon.TopologicalSimplex a → TangMember π K}
    (hQ : IsTangFamily Q) (hM : IsTangFamily M) (hQn : ∀ s, IsNormalAt i 0 (Q s).base)
    (hMn : ∀ s, IsNormalAt i (Fin.last (K i)) (M s).base)
    (α β : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
    (hagree : ∀ s, (labelModel π).select g (M s) = Q (α s)) :
    ∃ M' : Canon.TopologicalSimplex a → TangMember π K, IsTangFamily M' ∧
      (∀ s, (labelModel π).select g (M' s) = narrow 1 (Q (β s))) ∧
      ∀ s, α s = β s → M' s = narrow 1 (M s) := by
  obtain ⟨J, hM₀, hI, hJj, hJi⟩ := exists_narrowGrid hg hM hMn
  obtain ⟨hlt, hlo, hhi⟩ := step_spec K₀ i
  obtain ⟨δ, hδ, hblend⟩ := exists_blend hi hQ _ _ hlt hlo hhi
    (fun s j ↦ ⟨(step_mem_of_isNormalAt hi (hQn s) j 0).1,
      (step_mem_of_isNormalAt hi (hQn s) j _).2⟩)
    fun s j t ↦ ⟨t, (step_mem_of_isNormalAt hi (hQn s) j t).imp le_of_lt le_of_lt⟩
  -- the steps
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
  let N : ℝ := (N₀ : ℝ) + 1
  have hN : 0 < N := by positivity
  let d : ℝ := 1 / (16 * N)
  have hd : 0 < d := by positivity
  let bd : ℕ → ℝ := fun j ↦ 1 / 16 + 2 * d * j
  let γ := fun j : ℕ ↦ interpolate α β (projIcc (0 : ℝ) 1 zero_le_one (j / N))
  have key : ∀ j : ℕ, ∃ x : Canon.TopologicalSimplex a → TangMember π K, IsTangFamily x ∧
      (∀ s, (x s).base.lo = (J.lo · · s) ∧ (x s).base.hi = (J.hi · · s)) ∧
      (∀ s e, (e.2, s) ∈ J.box → bd j < e.2 i → (x s).label e = (Q (γ j s)).label e) ∧
      ∀ s e, (e.2, s) ∈ J.box → α s = β s → (x s).label e = (narrow 1 (M s)).label e := by
    intro j
    induction j with
    | zero =>
      refine ⟨_, hM₀, hI, fun s e he hlt ↦ ?_, fun _ _ _ _ ↦ rfl⟩
      rw [show γ 0 = α by simp [γ, interpolate_zero]]
      refine label_narrow_eq_of_select_eq hi (hQn _) (hagree s) ?_
        (mem_stepBox hg hJj (fun s ↦ (hJi s).2) he le_rfl (by simpa [bd] using hlt))
      rw [(hI s).1, (hI s).2]
      exact he
    | succ j ih =>
      obtain ⟨x, hx, hxI, hxQ, hxM⟩ := ih
      have hdist : ∀ s, dist (γ j s) (γ (j + 1) s) < δ := fun s ↦ by
        refine (dist_interpolate_le α β _ _ s).trans_lt (lt_of_le_of_lt ?_ hN₀)
        refine (abs_projIcc_sub_projIcc zero_le_one).trans (le_of_eq ?_)
        rw [div_sub_div_same, show ((j : ℝ) - ((j + 1 : ℕ) : ℝ)) = -1 by push_cast; ring,
          abs_div, abs_neg, abs_one, abs_of_pos hN]
      obtain ⟨G, hG, hGI, hGQ⟩ := hblend (γ j) (γ (j + 1)) hdist
        (fun t ↦ Real.smoothTransition ((t - (bd j + d)) / d))
        (Real.smoothTransition.contDiff.comp (by fun_prop))
        fun t ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      obtain ⟨z, hz, hzI, hzQ, hzx⟩ := exists_step hg hJj (fun s ↦ (hJi s).2) hx hG hxI hGI
        (γ := γ j) (le_add_of_nonneg_right (by positivity)) hd hxQ hGQ
      refine ⟨z, hz, hzI, fun s e he hlt ↦ hzQ s e he ?_, fun s e he hαβ ↦
        (hzx s e he ((interpolate_of_eq α β _ hαβ).trans (interpolate_of_eq α β _ hαβ).symm)).trans
          (hxM s e he hαβ)⟩
      exact lt_of_eq_of_lt (by simp only [bd]; push_cast; ring) hlt
  obtain ⟨x, hx, hxI, hxQ, hxM⟩ := key (N₀ + 1)
  have hγ : γ (N₀ + 1) = β := by
    simp [γ, N, show ((N₀ : ℝ) + 1) / ((N₀ : ℝ) + 1) = 1 from div_self (by positivity),
      interpolate_one]
  refine ⟨x, hx, fun s ↦ ?_, fun s hαβ ↦ ?_⟩
  · rw [hγ] at hxQ
    refine select_eq_narrow_one hi hlast hJj hJi hx hQ s _ (hQn (β s)) (hxI s)
      (lt_of_eq_of_lt ?_ (show (3 : ℝ) / 16 < 1 / 4 by norm_num)) (hxQ s)
    simp only [bd, d, N]
    push_cast
    field_simp
    norm_num
  · refine eq_of_label_eq hx hM₀ ((hxI s).1.trans (hI s).1.symm)
      ((hxI s).2.trans (hI s).2.symm) fun e he ↦ hxM s e ?_ hαβ
    rw [(hxI s).1, (hxI s).2] at he
    exact he

end TangleGeneral.Segal
