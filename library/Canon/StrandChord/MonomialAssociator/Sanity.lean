/-
Tests of the associator elements of non-associative monomials.
-/
import Canon.StrandChord.MonomialAssociator
import Canon.Lemmas.StrandChord.ChordSum

/-!
# Tests of the associator elements of non-associative monomials

Write `x` for the variable, the element `FreeMagma.of ()` of the free magma on one generator.

* The family: the associator elements have the properties that fix them, they are the only
  family with these properties, and they are the products of cabled associators along chains of
  steps.
* The operations: the cabling `Δ_{k,p,q}` and the placements `1_m ⊗ a`, `a ⊗ 1_m` on chords.
* Values: `Φ(x (x x), (x x) x)` is the Knizhnik–Zamolodchikov associator, with the term
  `(u₁₂ u₂₃ - u₂₃ u₁₂) / 24` of degree two, `Φ((x x) x, x (x x))` is its inverse, and in degree
  four the two chains from `x (x (x x))` to `((x x) x) x` give the pentagon relation.
* What fails: `Φ(x (x x), (x x) x)` is not `1` and is not `Φ((x x) x, x (x x))`; the family
  that is `1` everywhere does not have the properties.
-/

namespace StrandChord

namespace MonomialAssociatorSanity

open CompletedHorizontalAlgebra

/-! ### The properties that fix the associator elements -/

/-- The associator elements have the properties that fix them. -/
theorem isFamily_monomialAssociator : monomialAssociator.IsFamily monomialAssociator :=
  Classical.choose_spec monomialAssociator.exists_isFamily

/-- `Φ(u, v) = 1` for monomials of a degree below `3`. -/
theorem assoc_of_lt_three {n : ℕ} (hn : n < 3) {u v : FreeMagma Unit} (hu : u.length = n)
    (hv : v.length = n) : monomialAssociator n u v = 1 :=
  isFamily_monomialAssociator.1 n u v hn hu hv

/-- `Φ(w₁ (w₂ w₃), (w₁ w₂) w₃) = Δ_{n₁,n₂,n₃}(Φ_KZ)`, where `Δ_{n₁,n₂,n₃}` replaces the first
strand by the first `n₁` strands, the second by the next `n₂` and the third by the last `n₃`
strands. -/
theorem assoc_mul_mul {n : ℕ} (w₁ w₂ w₃ : FreeMagma Unit)
    (hn : w₁.length + w₂.length + w₃.length = n) :
    monomialAssociator n (w₁ * (w₂ * w₃)) (w₁ * w₂ * w₃) =
      CompletedHorizontalAlgebra.pull ℂ
        (fun c : Fin n => if c.val < w₁.length then some (0 : Fin 3) else
          if c.val < w₁.length + w₂.length then some 1 else some 2)
        horizontalKZAssociator := by
  rw [isFamily_monomialAssociator.2.1 n w₁ w₂ w₃ hn]
  unfold cabling
  refine congrArg (fun f => CompletedHorizontalAlgebra.pull ℂ f horizontalKZAssociator)
    (funext fun c => ?_)
  have hc := c.isLt
  rw [if_pos (show c.val < w₁.length + w₂.length + w₃.length by omega)]

/-- `Φ(w u, w v) = 1_m ⊗ Φ(u, v)`: the element `Φ(u, v)` on the last `n` of `m + n` strands. -/
theorem assoc_mul_left {n : ℕ} (w u v : FreeMagma Unit) (hu : u.length = n)
    (hv : v.length = n) :
    monomialAssociator (w.length + n) (w * u) (w * v) =
      CompletedHorizontalAlgebra.pull ℂ
        (Fin.addCases (fun _ : Fin w.length => none) fun j : Fin n => some j)
        (monomialAssociator n u v) :=
  isFamily_monomialAssociator.2.2.1 n w u v hu hv

/-- `Φ(u w, v w) = Φ(u, v) ⊗ 1_m`: the element `Φ(u, v)` on the first `n` of `n + m`
strands. -/
theorem assoc_mul_right {n : ℕ} (u v w : FreeMagma Unit) (hu : u.length = n)
    (hv : v.length = n) :
    monomialAssociator (n + w.length) (u * w) (v * w) =
      CompletedHorizontalAlgebra.pull ℂ
        (Fin.addCases (fun j : Fin n => some j) fun _ : Fin w.length => none)
        (monomialAssociator n u v) :=
  isFamily_monomialAssociator.2.2.2.1 n u v w hu hv

/-- `Φ(u, v) = Φ(u, w) * Φ(w, v)` for monomials of one degree. -/
theorem assoc_trans {n : ℕ} {u v w : FreeMagma Unit} (hu : u.length = n) (hv : v.length = n)
    (hw : w.length = n) :
    monomialAssociator n u v = monomialAssociator n u w * monomialAssociator n w v :=
  isFamily_monomialAssociator.2.2.2.2.1 n u v w hu hv hw

/-- When `u` or `v` is not of degree `n` the value is `1`. -/
theorem assoc_of_length_ne {n : ℕ} {u v : FreeMagma Unit} (h : ¬(u.length = n ∧ v.length = n)) :
    monomialAssociator n u v = 1 :=
  isFamily_monomialAssociator.2.2.2.2.2 n u v h

/-- The associator elements are the products of cabled Knizhnik–Zamolodchikov associators along
the chains of steps to the left-normed monomial. -/
theorem eq_family : monomialAssociator = MonomialCoherence.family := by
  funext n u v
  by_cases h : u.length = n ∧ v.length = n
  · exact MonomialCoherence.eq_family monomialAssociator
      (fun n hn u v hu hv => isFamily_monomialAssociator.1 n u v hn hu hv)
      isFamily_monomialAssociator.2.1 isFamily_monomialAssociator.2.2.2.1
      isFamily_monomialAssociator.2.2.2.2.1 h.1 h.2
  · rw [assoc_of_length_ne h, MonomialCoherence.family_of_not h]

/-- The properties fix the family: a family with them is the family of the associator
elements. -/
theorem unique
    (Ψ : (n : ℕ) → FreeMagma Unit → FreeMagma Unit → CompletedHorizontalAlgebra ℂ (Fin n))
    (hΨ : monomialAssociator.IsFamily Ψ) : Ψ = monomialAssociator := by
  rw [eq_family]
  funext n u v
  by_cases h : u.length = n ∧ v.length = n
  · exact MonomialCoherence.eq_family Ψ (fun n hn u v hu hv => hΨ.1 n u v hn hu hv) hΨ.2.1
      hΨ.2.2.2.1 hΨ.2.2.2.2.1 h.1 h.2
  · rw [hΨ.2.2.2.2.2 n u v h, MonomialCoherence.family_of_not h]

/-- The associator element of a monomial and itself is `1`. -/
theorem assoc_self {n : ℕ} {u : FreeMagma Unit} (hu : u.length = n) :
    monomialAssociator n u u = 1 := by
  rw [eq_family]
  exact MonomialCoherence.family_self hu

/-- `Φ(u, v)` and `Φ(v, u)` are inverse to each other. -/
theorem assoc_mul_assoc {n : ℕ} {u v : FreeMagma Unit} (hu : u.length = n) (hv : v.length = n) :
    monomialAssociator n u v * monomialAssociator n v u = 1 := by
  rw [← assoc_trans hu hu hv, assoc_self hu]

/-- Every value of the family is invertible, with `Φ(u, v) * Φ(v, u) = 1` for every index `n` and
all monomials: for two monomials of degree `n` this is the third property, and for the other
pairs both factors are the value `1` of the normalisation. -/
theorem assoc_mul_assoc_of_any (n : ℕ) (u v : FreeMagma Unit) :
    monomialAssociator n u v * monomialAssociator n v u = 1 := by
  by_cases h : u.length = n ∧ v.length = n
  · exact assoc_mul_assoc h.1 h.2
  · rw [assoc_of_length_ne h, assoc_of_length_ne fun h' => h ⟨h'.2, h'.1⟩, one_mul]

/-! ### The algebra of horizontal chord diagrams, the cabling and the placements -/

/-- The chord between two different strands is a horizontal diagram with one chord. -/
theorem of_chord_mem_horizontalPart (n : ℕ) {j k : Fin n} (h : j ≠ k) :
    ChordAlgebra.of ℂ (Fin n) (Diagram.chord j k) ∈ ChordAlgebra.horizontalPart ℂ (Fin n) 1 :=
  ChordAlgebra.of_chord_mem_horizontalPart ℂ h

/-- On one strand there is no horizontal diagram with one chord. -/
theorem horizontalPart_one_strand : ChordAlgebra.horizontalPart ℂ (Fin 1) 1 = ⊥ := by
  unfold ChordAlgebra.horizontalPart
  rw [pow_one, Submodule.span_eq_bot]
  rintro _ ⟨i, j, hij, -⟩
  exact absurd (Subsingleton.elim i j) hij

/-- The chord with both ends on one strand is not horizontal. -/
theorem of_chord_self_notMem_horizontalPart (n : ℕ) (j : Fin n) :
    ChordAlgebra.of ℂ (Fin n) (Diagram.chord j j) ∉ ChordAlgebra.horizontalPart ℂ (Fin n) 1 := by
  intro h
  have h1 := ChordAlgebra.pull_mem_horizontalPart ℂ (fun _ : Fin 1 => some j) 1 _ h
  rw [horizontalPart_one_strand, Submodule.mem_bot, ChordAlgebra.pull_of_chord_self] at h1
  have hf : Finset.univ.filter (fun _ : Fin 1 => some j = some j) = {0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => trivial⟩
  rw [hf, Finset.sum_singleton, Finset.sum_singleton] at h1
  exact ChordAlgebra.of_ne_zero ℂ (Fin 1) _ h1

/-- The completed algebra of horizontal chord diagrams is a part of the completed algebra of
all chord diagrams on the same strands. -/
theorem toCompleted_injective (n : ℕ) :
    Function.Injective (CompletedHorizontalAlgebra.toCompleted ℂ (Fin n)) :=
  CompletedHorizontalAlgebra.toCompleted_injective ℂ (Fin n)

/-- The cabling `Δ_{1,1,1}` is the identity. -/
theorem cabling_three (a : CompletedHorizontalAlgebra ℂ (Fin 3)) : cabling ℂ 3 1 1 1 a = a :=
  cabling_one_one_one ℂ a

/-- The cabling `Δ_{1,2,1}` on four strands doubles the second strand: the term of degree one
of the image of the chord `u₁₂` is `u₁₂ + u₁₃`. -/
theorem component_one_cabling_chord :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 4)) 1
        (cabling ℂ 4 1 2 1
          (GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin 3)) 1
            ⟨ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1),
              ChordAlgebra.of_chord_mem_horizontalPart ℂ (by decide)⟩)) =
      ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 0 1) +
        ChordAlgebra.of ℂ (Fin 4) (Diagram.chord 0 2) := by
  unfold cabling
  rw [component_pull, GradedCompletion.component_ofHomogeneous_self]
  show ChordAlgebra.pull ℂ _ (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) = _
  rw [ChordAlgebra.pull_of_chord ℂ _ (by decide),
    show Finset.univ.filter (fun a : Fin 4 => (if a.val < 1 then some (0 : Fin 3) else
      if a.val < 1 + 2 then some 1 else if a.val < 1 + 2 + 1 then some 2 else none) = some 0) =
      {0} from by decide,
    show Finset.univ.filter (fun a : Fin 4 => (if a.val < 1 then some (0 : Fin 3) else
      if a.val < 1 + 2 then some 1 else if a.val < 1 + 2 + 1 then some 2 else none) = some 1) =
      {1, 2} from by decide,
    Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton]

/-- `1_m ⊗ a` moves every strand by `m` places: the term of degree one of `1_m ⊗ u_{jk}` is the
chord between the strands `m + j` and `m + k`. -/
theorem component_one_placeLast_chord (m n : ℕ) {j k : Fin n} (h : j ≠ k) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin (m + n))) 1
        (placeLast ℂ m n
          (GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
            ⟨ChordAlgebra.of ℂ (Fin n) (Diagram.chord j k),
              ChordAlgebra.of_chord_mem_horizontalPart ℂ h⟩)) =
      ChordAlgebra.of ℂ (Fin (m + n)) (Diagram.chord (Fin.natAdd m j) (Fin.natAdd m k)) := by
  have hf : ∀ i : Fin n, Finset.univ.filter (fun a : Fin (m + n) =>
      Fin.addCases (fun _ : Fin m => (none : Option (Fin n))) (fun j : Fin n => some j) a =
        some i) = {Fin.natAdd m i} := by
    intro i
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine Fin.addCases (fun b => ?_) (fun b => ?_) a
    · rw [Fin.addCases_left]
      refine ⟨fun hc => absurd hc (by simp), fun hc => ?_⟩
      have hv := congrArg Fin.val hc
      rw [Fin.val_castAdd, Fin.val_natAdd] at hv
      have := b.isLt
      omega
    · rw [Fin.addCases_right]
      refine ⟨fun hc => by rw [Option.some.inj hc], fun hc => ?_⟩
      rw [(Fin.natAdd_injective n m) hc]
  unfold placeLast
  rw [component_pull, GradedCompletion.component_ofHomogeneous_self]
  show ChordAlgebra.pull ℂ _ (ChordAlgebra.of ℂ (Fin n) (Diagram.chord j k)) = _
  rw [ChordAlgebra.pull_of_chord ℂ _ h, hf, hf, Finset.sum_singleton, Finset.sum_singleton]

/-- `a ⊗ 1_m` keeps the strands: the term of degree one of `u_{jk} ⊗ 1_m` is the chord between
the strands `j` and `k`. -/
theorem component_one_placeFirst_chord (n m : ℕ) {j k : Fin n} (h : j ≠ k) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin (n + m))) 1
        (placeFirst ℂ n m
          (GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
            ⟨ChordAlgebra.of ℂ (Fin n) (Diagram.chord j k),
              ChordAlgebra.of_chord_mem_horizontalPart ℂ h⟩)) =
      ChordAlgebra.of ℂ (Fin (n + m)) (Diagram.chord (Fin.castAdd m j) (Fin.castAdd m k)) := by
  have hf : ∀ i : Fin n, Finset.univ.filter (fun a : Fin (n + m) =>
      Fin.addCases (fun j : Fin n => some j) (fun _ : Fin m => (none : Option (Fin n))) a =
        some i) = {Fin.castAdd m i} := by
    intro i
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine Fin.addCases (fun b => ?_) (fun b => ?_) a
    · rw [Fin.addCases_left]
      refine ⟨fun hc => by rw [Option.some.inj hc], fun hc => ?_⟩
      rw [(Fin.castAdd_injective n m) hc]
    · rw [Fin.addCases_right]
      refine ⟨fun hc => absurd hc (by simp), fun hc => ?_⟩
      have hv := congrArg Fin.val hc
      rw [Fin.val_castAdd, Fin.val_natAdd] at hv
      have := i.isLt
      omega
  unfold placeFirst
  rw [component_pull, GradedCompletion.component_ofHomogeneous_self]
  show ChordAlgebra.pull ℂ _ (ChordAlgebra.of ℂ (Fin n) (Diagram.chord j k)) = _
  rw [ChordAlgebra.pull_of_chord ℂ _ h, hf, hf, Finset.sum_singleton, Finset.sum_singleton]

/-! ### Values -/

/-- `Φ(x (x x), (x x) x)` is the Knizhnik–Zamolodchikov associator. -/
theorem assoc_three :
    monomialAssociator 3 (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
        (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) =
      horizontalKZAssociator := by
  rw [isFamily_monomialAssociator.2.1 3 (FreeMagma.of ()) (FreeMagma.of ()) (FreeMagma.of ())
    rfl]
  exact cabling_one_one_one ℂ _

/-- In the completed algebra of all chord diagrams on three strands, `Φ(x (x x), (x x) x)` is
the element `kzAssociator`. -/
theorem toCompleted_assoc_three :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin 3)
        (monomialAssociator 3 (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
          (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())) =
      kzAssociator := by
  rw [assoc_three, toCompleted_horizontalKZAssociator]

/-- `Φ((x x) x, x (x x))` is the inverse of the Knizhnik–Zamolodchikov associator. -/
theorem assoc_three_symm :
    monomialAssociator 3 (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
        (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())) =
      Ring.inverse horizontalKZAssociator := by
  have h1 := assoc_mul_assoc (n := 3)
    (u := FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
    (v := FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) rfl rfl
  have h2 := assoc_mul_assoc (n := 3)
    (u := FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
    (v := FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())) rfl rfl
  rw [assoc_three] at h1 h2
  exact (Ring.inverse_unit ⟨_, _, h1, h2⟩).symm

/-- `Φ(x (x x), (x x) x) = 1 + (u₁₂ u₂₃ - u₂₃ u₁₂) / 24 + (terms of degree at least three)`. -/
theorem component_assoc_three :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 0
        (monomialAssociator 3 (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
          (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())) = 1 ∧
      GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 1
        (monomialAssociator 3 (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
          (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())) = 0 ∧
      GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 2
        (monomialAssociator 3 (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
          (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())) =
        (24 : ℂ)⁻¹ • (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
            ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
            ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) := by
  rw [assoc_three]
  exact ⟨component_zero_horizontalKZAssociator, component_one_horizontalKZAssociator,
    component_two_horizontalKZAssociator⟩

/-- The term of degree two of `Φ((x x) x, x (x x))` is `-(u₁₂ u₂₃ - u₂₃ u₁₂) / 24`. -/
theorem component_two_assoc_three_symm :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 2
        (monomialAssociator 3 (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
          (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))) =
      -((24 : ℂ)⁻¹ • (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
        ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1))) := by
  rw [assoc_three_symm, KohnoDrinfeld.component_two_inverse
    component_zero_horizontalKZAssociator component_one_horizontalKZAssociator,
    component_two_horizontalKZAssociator]

/-- In degree four, along the chain `x (x (x x)) → (x x) (x x) → ((x x) x) x`:
`Φ(x (x (x x)), ((x x) x) x) = Δ_{1,1,2}(Φ_KZ) * Δ_{2,1,1}(Φ_KZ)`. -/
theorem assoc_four :
    monomialAssociator 4
        (FreeMagma.of () * (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())))
        (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) =
      cabling ℂ 4 1 1 2 horizontalKZAssociator * cabling ℂ 4 2 1 1 horizontalKZAssociator := by
  have e1 : monomialAssociator 4
      (FreeMagma.of () * (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())))
      (FreeMagma.of () * FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())) =
      cabling ℂ 4 1 1 2 horizontalKZAssociator :=
    isFamily_monomialAssociator.2.1 4 (FreeMagma.of ()) (FreeMagma.of ())
      (FreeMagma.of () * FreeMagma.of ()) rfl
  have e2 : monomialAssociator 4
      (FreeMagma.of () * FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
      (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) =
      cabling ℂ 4 2 1 1 horizontalKZAssociator :=
    isFamily_monomialAssociator.2.1 4 (FreeMagma.of () * FreeMagma.of ()) (FreeMagma.of ())
      (FreeMagma.of ()) rfl
  rw [assoc_trans (n := 4)
    (w := FreeMagma.of () * FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())) rfl rfl rfl,
    e1, e2]

/-- In degree four, along the chain
`x (x (x x)) → x ((x x) x) → (x (x x)) x → ((x x) x) x`:
`Φ(x (x (x x)), ((x x) x) x) = (1 ⊗ Φ_KZ) * Δ_{1,2,1}(Φ_KZ) * (Φ_KZ ⊗ 1)`.  With `assoc_four`
this is the pentagon relation of the Knizhnik–Zamolodchikov associator. -/
theorem assoc_four_long :
    monomialAssociator 4
        (FreeMagma.of () * (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())))
        (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) =
      placeLast ℂ 1 3 horizontalKZAssociator * cabling ℂ 4 1 2 1 horizontalKZAssociator *
        placeFirst ℂ 3 1 horizontalKZAssociator := by
  have e1 : monomialAssociator 4
      (FreeMagma.of () * (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())))
      (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())) =
      placeLast ℂ 1 3 (monomialAssociator 3
        (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
        (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())) :=
    isFamily_monomialAssociator.2.2.1 3 (FreeMagma.of ())
      (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
      (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) rfl rfl
  have e2 : monomialAssociator 4
      (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()))
      (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of ()) =
      cabling ℂ 4 1 2 1 horizontalKZAssociator :=
    isFamily_monomialAssociator.2.1 4 (FreeMagma.of ()) (FreeMagma.of () * FreeMagma.of ())
      (FreeMagma.of ()) rfl
  have e3 : monomialAssociator 4
      (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of ())
      (FreeMagma.of () * FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) =
      placeFirst ℂ 3 1 (monomialAssociator 3
        (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
        (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())) :=
    isFamily_monomialAssociator.2.2.2.1 3
      (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
      (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) (FreeMagma.of ()) rfl rfl
  rw [assoc_three] at e1 e3
  rw [assoc_trans (n := 4)
      (w := FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of ()) rfl rfl rfl,
    assoc_trans (n := 4)
      (v := FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()) * FreeMagma.of ())
      (w := FreeMagma.of () * (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()))
      rfl rfl rfl, e1, e2, e3]

/-! ### What fails -/

/-- `Φ(x (x x), (x x) x)` is not `1`. -/
theorem assoc_three_ne_one :
    monomialAssociator 3 (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
      (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) ≠ 1 := by
  intro h
  have h2 := component_assoc_three.2.2
  rw [h, GradedCompletion.component_one, if_neg (by decide)] at h2
  refine ChordAlgebra.of_chord_commutator_ne_zero ℂ two_ne_zero ?_
  exact (smul_eq_zero.mp h2.symm).resolve_left (by norm_num)

/-- `Φ(x (x x), (x x) x)` is not `Φ((x x) x, x (x x))`: the order of the two monomials
matters. -/
theorem assoc_three_ne_symm :
    monomialAssociator 3 (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ()))
        (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ()) ≠
      monomialAssociator 3 (FreeMagma.of () * FreeMagma.of () * FreeMagma.of ())
        (FreeMagma.of () * (FreeMagma.of () * FreeMagma.of ())) := by
  intro h
  have h2 := component_assoc_three.2.2
  rw [h, component_two_assoc_three_symm] at h2
  have hW := ChordAlgebra.of_chord_commutator_ne_zero ℂ two_ne_zero
  generalize ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
      ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
    ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
      ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) = W at h2 hW
  have h3 : (12 : ℂ)⁻¹ • W = 0 := by
    rw [show (12 : ℂ)⁻¹ = (24 : ℂ)⁻¹ + (24 : ℂ)⁻¹ from by norm_num, add_smul]
    nth_rewrite 1 [← h2]
    exact neg_add_cancel _
  exact hW ((smul_eq_zero.mp h3).resolve_left (by norm_num))

/-- The family that is `1` everywhere does not have the properties of the associator
elements. -/
theorem not_isFamily_one : ¬ monomialAssociator.IsFamily fun _ _ _ => 1 := by
  intro h
  have h1 : (1 : CompletedHorizontalAlgebra ℂ (Fin 3)) =
      cabling ℂ 3 1 1 1 horizontalKZAssociator :=
    h.2.1 3 (FreeMagma.of ()) (FreeMagma.of ()) (FreeMagma.of ()) rfl
  rw [cabling_one_one_one] at h1
  have h2 := component_two_horizontalKZAssociator
  rw [← h1, GradedCompletion.component_one, if_neg (by decide)] at h2
  refine ChordAlgebra.of_chord_commutator_ne_zero ℂ two_ne_zero ?_
  exact (smul_eq_zero.mp h2.symm).resolve_left (by norm_num)

end MonomialAssociatorSanity

end StrandChord
