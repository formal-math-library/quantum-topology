/-
Loose systems of coloured curves on a surface and the markings of their crossings.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Code

/-!
# Loose systems of curves

A loose system is a finite family of closed curves on a surface, coloured by three colours, such
that curves of one colour are disjoint, curves of two colours are transverse and no point lies on
curves of all three colours; the numbers of curves are free and no pair of colours need be a
Heegaard diagram.  Its crossings make a marking, and any two markings of one system are related.

## Main definitions and results

* `HandleCalculus.IsLooseSystem`, `HandleCalculus.IsMarkingOf`.
* `HandleCalculus.IsMarkingOf.related`: two markings of one system are related.
* `HandleCalculus.IsLooseSystem.exists_isMarkingOf`: every loose system has a marking.
-/

open Set Function Module Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {I : Type*} {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The curves `γ i` of colours `col i` form a **loose system**. -/
structure IsLooseSystem (col : I → Fin 3) (γ : I → SimpleClosedCurve (𝓡 2) F) : Prop where
  /-- Curves of one colour are disjoint. -/
  disjoint : ∀ i j, col i = col j → i ≠ j → Disjoint (γ i).range (γ j).range
  /-- Curves of two colours are transverse. -/
  transverse : ∀ i j, col i ≠ col j → (γ i).IsTransverse (γ j)
  /-- No point lies on curves of three colours. -/
  noTriple : ∀ i j l, col i ≠ col j → col j ≠ col l → col l ≠ col i → ∀ z,
    z ∈ (γ i).range → z ∈ (γ j).range → z ∉ (γ l).range

variable {col : I → Fin 3} {γ : I → SimpleClosedCurve (𝓡 2) F}

/-- A point of two curves of one colour belongs to one curve. -/
theorem IsLooseSystem.eq_of_mem (h : IsLooseSystem col γ) {i j : I} (hc : col i = col j) {z : F}
    (hi : z ∈ (γ i).range) (hj : z ∈ (γ j).range) : i = j :=
  by_contra fun hne => disjoint_left.1 (h.disjoint i j hc hne) hi hj

variable [IsManifold (𝓡 2) ∞ F]

/-- The vectors `v`, `w` are a positive frame at the point `z`. -/
def IsPositivePair (o : ManifoldOrientation (𝓡 2) F) (z : F) (v w : EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  IsPositiveFrame (o.orient z) (![v, w] ∘ Fin.cast finrank_euclideanSpace_fin)

variable {X Y : Type}

/-- The marking `M` records the common points of curves of different colours of `γ`, the crossing
`x` standing for the point `pt x`, with positions within one period on every curve. -/
structure IsMarkingOf (o : ManifoldOrientation (𝓡 2) F) (γ : I → SimpleClosedCurve (𝓡 2) F)
    (M : Marking col X) (pt : X → F) : Prop where
  /-- A point is recorded once. -/
  injective : Injective pt
  /-- A crossing is at its position on each of its curves. -/
  apply_pos : ∀ x i, M.On x i → γ i (M.pos x i) = pt x
  /-- A crossing lies on every curve through its point. -/
  on_of_mem : ∀ x i, pt x ∈ (γ i).range → M.On x i
  /-- Every common point of two colours is recorded. -/
  exists_crossing : ∀ i j z, col i ≠ col j → z ∈ (γ i).range → z ∈ (γ j).range → ∃ x, pt x = z
  /-- The positions on a curve lie within one period. -/
  windowed : M.IsWindowed
  /-- The signs. -/
  sign_iff : ∀ x, M.sign x = 1 ↔ IsPositivePair o (pt x)
    ((γ (M.curve x (M.miss x + 1))).velocity (M.time x (M.miss x + 1)))
    ((γ (M.curve x (M.miss x + 2))).velocity (M.time x (M.miss x + 2)))

variable {o : ManifoldOrientation (𝓡 2) F} {M : Marking col X} {N : Marking col Y} {pt : X → F}
  {pt' : Y → F}

/-- The two colours after a missed colour differ from it. -/
theorem add_one_ne (m : Fin 3) : m + 1 ≠ m ∧ m + 2 ≠ m ∧ m + 1 ≠ m + 2 := by
  fin_cases m <;> decide

namespace IsMarkingOf

/-- A crossing is on a curve exactly when its point is. -/
theorem on_iff (h : IsMarkingOf o γ M pt) {x : X} {i : I} :
    M.On x i ↔ pt x ∈ (γ i).range :=
  ⟨fun hx => ⟨_, h.apply_pos x i hx⟩, h.on_of_mem x i⟩

/-- A crossing lies at its point on the curve of a colour that it does not miss. -/
theorem apply_time (h : IsMarkingOf o γ M pt) {x : X} {c : Fin 3} (hc : c ≠ M.miss x) :
    γ (M.curve x c) (M.time x c) = pt x := by
  rw [← Marking.pos_curve hc]
  exact h.apply_pos x _ (Marking.on_curve hc)

/-- Two markings of a system name the same points. -/
theorem exists_equiv (h : IsMarkingOf o γ M pt) (h' : IsMarkingOf o γ N pt') :
    ∃ e : X ≃ Y, ∀ x, pt' (e x) = pt x := by
  have key : ∀ {A B : Type} {M₁ : Marking col A} {M₂ : Marking col B} {p₁ : A → F} {p₂ : B → F},
      IsMarkingOf o γ M₁ p₁ → IsMarkingOf o γ M₂ p₂ → ∀ a, ∃ b, p₂ b = p₁ a := by
    intro A B M₁ M₂ p₁ p₂ h₁ h₂ a
    obtain ⟨ne1, ne2, ne12⟩ := add_one_ne (M₁.miss a)
    exact h₂.exists_crossing _ _ _
      (by rw [M₁.col_curve a _ ne1, M₁.col_curve a _ ne2]; exact ne12)
      ⟨_, h₁.apply_time ne1⟩ ⟨_, h₁.apply_time ne2⟩
  choose f hf using key h h'
  choose g hg using key h' h
  exact ⟨⟨f, g, fun x => h.injective ((hg _).trans (hf x)),
    fun y => h'.injective ((hf _).trans (hg y))⟩, hf⟩

/-- A bijection of two markings that keeps the points keeps the missed colours. -/
theorem miss_eq (hl : IsLooseSystem col γ) (h : IsMarkingOf o γ M pt)
    (h' : IsMarkingOf o γ N pt') {x : X} {y : Y} (he : pt' y = pt x) : N.miss y = M.miss x := by
  by_contra hne
  obtain ⟨ne1, ne2, ne12⟩ := add_one_ne (M.miss x)
  have hmem := h'.apply_time (x := y) (c := M.miss x) (Ne.symm hne)
  refine hl.noTriple (M.curve x (M.miss x + 1)) (M.curve x (M.miss x + 2))
    (N.curve y (M.miss x)) ?_ ?_ ?_ (pt x) ⟨_, h.apply_time ne1⟩ ⟨_, h.apply_time ne2⟩
    ⟨_, hmem.trans he⟩
  · rw [M.col_curve x _ ne1, M.col_curve x _ ne2]; exact ne12
  · rw [M.col_curve x _ ne2, N.col_curve y _ (Ne.symm hne)]; exact ne2
  · rw [M.col_curve x _ ne1, N.col_curve y _ (Ne.symm hne)]; exact ne1.symm

/-- A bijection of two markings that keeps the points keeps the curves. -/
theorem curve_eq (hl : IsLooseSystem col γ) (h : IsMarkingOf o γ M pt)
    (h' : IsMarkingOf o γ N pt') {x : X} {y : Y} (he : pt' y = pt x) {c : Fin 3}
    (hc : c ≠ M.miss x) : N.curve y c = M.curve x c := by
  have hc' : c ≠ N.miss y := by rwa [miss_eq hl h h' he]
  exact hl.eq_of_mem ((N.col_curve y c hc').trans (M.col_curve x c hc).symm)
    ⟨_, (h'.apply_time hc').trans he⟩ ⟨_, h.apply_time hc⟩

/-- A bijection of two markings that keeps the points moves the positions by periods. -/
theorem exists_time_eq (hl : IsLooseSystem col γ) (h : IsMarkingOf o γ M pt)
    (h' : IsMarkingOf o γ N pt') {x : X} {y : Y} (he : pt' y = pt x) {c : Fin 3}
    (hc : c ≠ M.miss x) : ∃ z : ℤ, N.time y c = M.time x c + z := by
  have hc' : c ≠ N.miss y := by rwa [miss_eq hl h h' he]
  refine (γ (M.curve x c)).injective_mod _ _ ?_
  have h₂ := h'.apply_time hc'
  rw [curve_eq hl h h' he hc, he] at h₂
  rw [h.apply_time hc]
  exact h₂.symm

/-- A bijection of two markings that keeps the points keeps the signs. -/
theorem sign_eq (hl : IsLooseSystem col γ) (h : IsMarkingOf o γ M pt)
    (h' : IsMarkingOf o γ N pt') {x : X} {y : Y} (he : pt' y = pt x) : N.sign y = M.sign x := by
  obtain ⟨ne1, ne2, -⟩ := add_one_ne (M.miss x)
  obtain ⟨z₁, hz₁⟩ := exists_time_eq hl h h' he ne1
  obtain ⟨z₂, hz₂⟩ := exists_time_eq hl h h' he ne2
  have key : N.sign y = 1 ↔ M.sign x = 1 := by
    rw [h'.sign_iff, h.sign_iff, miss_eq hl h h' he, curve_eq hl h h' he ne1,
      curve_eq hl h h' he ne2, hz₁, hz₂, SimpleClosedCurve.velocity_add_int,
      SimpleClosedCurve.velocity_add_int, he]
  rcases Int.units_eq_one_or (N.sign y) with hy | hy <;>
    rcases Int.units_eq_one_or (M.sign x) with hx | hx <;> simp_all

/-- The crossings may be named by any type in bijection with the points. -/
theorem comap (h : IsMarkingOf o γ M pt) (e : Y ≃ X) :
    IsMarkingOf o γ (M.comap e e.injective) (pt ∘ e) where
  injective := h.injective.comp e.injective
  apply_pos y i := h.apply_pos (e y) i
  on_of_mem y i := h.on_of_mem (e y) i
  exists_crossing i j z hc hi hj := by
    obtain ⟨x, hx⟩ := h.exists_crossing i j z hc hi hj
    exact ⟨e.symm x, by simp [hx]⟩
  windowed i x y hx hy := h.windowed i (e x) (e y) hx hy
  sign_iff y := h.sign_iff (e y)

/-- Two markings of one loose system are related. -/
theorem related (hl : IsLooseSystem col γ) (h : IsMarkingOf o γ M pt)
    (h' : IsMarkingOf o γ N pt') : M.Related N := by
  obtain ⟨e, he⟩ := h.exists_equiv h'
  refine (Marking.Related.base (N := N.comap e e.injective) h.windowed (h'.comap e).windowed
    (funext fun x => miss_eq hl h h' (he x)) (funext fun x => sign_eq hl h h' (he x))
    (fun x _ hc => curve_eq hl h h' (he x) hc)
    fun x _ hc => exists_time_eq hl h h' (he x) hc).trans ?_
  exact .equiv e ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ ht => ht⟩

end IsMarkingOf

variable [T2Space F] [Finite I]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] [Finite I] in
/-- The common points of curves of different colours. -/
def crossingSet (col : I → Fin 3) (γ : I → SimpleClosedCurve (𝓡 2) F) : Set F :=
  {z | ∃ i j, col i ≠ col j ∧ z ∈ (γ i).range ∧ z ∈ (γ j).range}

/-- A loose system has finitely many crossings. -/
theorem IsLooseSystem.finite_crossingSet (hl : IsLooseSystem col γ)
    (o : ManifoldOrientation (𝓡 2) F) : (crossingSet col γ).Finite := by
  refine ((finite_iUnion (ι := {p : I × I // col p.1 ≠ col p.2}) fun p =>
    finite_inter_range o (hl.transverse p.1.1 p.1.2 p.2))).subset ?_
  rintro z ⟨i, j, hc, hi, hj⟩
  exact mem_iUnion.2 ⟨⟨(i, j), hc⟩, hi, hj⟩

/-- A loose system has a marking with positions in given periods. -/
theorem IsLooseSystem.exists_isMarkingOf (hl : IsLooseSystem col γ)
    (o : ManifoldOrientation (𝓡 2) F) (start : I → ℝ) :
    ∃ (X : Type) (_ : Finite X) (M : Marking col X) (pt : X → F), IsMarkingOf o γ M pt ∧
      ∀ x i, M.On x i → M.pos x i ∈ Ico (start i) (start i + 1) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := (hl.finite_crossingSet o).to_subtype.exists_equiv_fin
  set pt : Fin n → F := fun x => (e.symm x : F) with hpt
  have hinj : Injective pt := Subtype.val_injective.comp e.symm.injective
  have hm : ∀ x, ∃ (m : Fin 3) (f : Fin 3 → I), (∀ c, c ≠ m → col (f c) = c) ∧
      (∀ c, c ≠ m → pt x ∈ (γ (f c)).range) ∧ ∀ i, col i = m → pt x ∉ (γ i).range := by
    intro x
    obtain ⟨i, j, hc, hi, hj⟩ := (e.symm x).2
    obtain ⟨m, hmi, hmj⟩ : ∃ m, m ≠ col i ∧ m ≠ col j := by
      generalize col i = a, col j = b at hc
      revert hc
      revert a b
      decide
    have h3 : ∀ c, c ≠ m → c ≠ col i → c = col j := by
      generalize col i = a, col j = b at hc hmi hmj
      revert hc hmi hmj
      revert a b m
      decide
    refine ⟨m, fun c => if c = col i then i else j, fun c hcm => ?_, fun c _ => ?_,
      fun l hl' => hl.noTriple i j l hc (hl' ▸ hmj.symm) (hl' ▸ hmi) _ hi hj⟩
    · show col (if c = col i then i else j) = c
      split_ifs with h
      · exact h.symm
      · exact (h3 c hcm h).symm
    · show pt x ∈ (γ (if c = col i then i else j)).range
      split_ifs <;> assumption
  choose m f hf hfm hmiss using hm
  have hon : ∀ x i, pt x ∈ (γ i).range → col i ≠ m x ∧ f x (col i) = i := fun x i hi =>
    ⟨fun h => hmiss x i h hi,
      hl.eq_of_mem (hf x _ fun h => hmiss x i h hi) (hfm x _ fun h => hmiss x i h hi) hi⟩
  have ht : ∀ x c, ∃ t ∈ Ico (start (f x c)) (start (f x c) + 1),
      c ≠ m x → γ (f x c) t = pt x := fun x c => by
    by_cases hc : c = m x
    · exact ⟨_, left_mem_Ico.2 (lt_add_one _), fun h => absurd hc h⟩
    · obtain ⟨s, hs⟩ := hfm x c hc
      obtain ⟨t, ht, hts⟩ := (γ (f x c)).periodic.exists_mem_Ico one_pos s (start (f x c))
      exact ⟨t, ht, fun _ => hts.symm.trans hs⟩
  choose t htI ht using ht
  let sgn : Fin n → ℤˣ := fun x => if IsPositivePair o (pt x)
    ((γ (f x (m x + 1))).velocity (t x (m x + 1)))
    ((γ (f x (m x + 2))).velocity (t x (m x + 2))) then 1 else -1
  let M : Marking col (Fin n) := ⟨m, f, t, sgn, hf, fun x y c hx hy hxy he => hinj
    ((ht x c hx).symm.trans (by rw [hxy, he]; exact ht y c hy))⟩
  have hwin : ∀ x i, M.On x i → M.pos x i ∈ Ico (start i) (start i + 1) := fun x i hx => by
    have := htI x (col i)
    rw [show f x (col i) = i from hx.2] at this
    exact this
  refine ⟨Fin n, inferInstance, M, pt, ⟨hinj, fun x i hx => ?_, hon,
    fun i j z hc hi hj => ⟨e ⟨z, i, j, hc, hi, hj⟩, by simp [hpt]⟩, fun i x y hx hy => ?_,
    fun x => ?_⟩, hwin⟩
  · have := ht x (col i) hx.1
    rwa [show f x (col i) = i from hx.2] at this
  · have h₁ := hwin x i hx
    have h₂ := hwin y i hy
    exact abs_sub_lt_iff.2 ⟨by linarith [h₁.2, h₂.1], by linarith [h₂.2, h₁.1]⟩
  · simp only [M, sgn]
    split_ifs with h <;> simp [h]

end HandleCalculus

end
