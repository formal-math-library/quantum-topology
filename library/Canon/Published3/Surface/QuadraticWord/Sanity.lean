import Canon.Published3.Surface.QuadraticWord
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Tests for quadratic words in standard form

If the factors use every generator once, every generator occurs exactly twice in their word. The
word lies in the commutator subgroup exactly when no factor is a square. The relator of the closed
orientable surface of genus `g` is such a word. An automorphism of the free group carries the
relator `a b a⁻¹ b` of the Klein bottle to one.
-/

namespace Published3.QuadraticWord.Sanity

open commutatorElement

variable {X : Type*}

/-- The letters of a factor, with `true` for a generator and `false` for its inverse. -/
private def letters : (X × X) ⊕ X → List (X × Bool)
  | .inl (a, b) => [(a, true), (b, true), (a, false), (b, false)]
  | .inr c => [(c, true), (c, true)]

/-- The generators that a factor uses. -/
private def generators : (X × X) ⊕ X → List X := Sum.elim (fun p => [p.1, p.2]) fun c => [c]

private theorem quadraticWord_cons (f : (X × X) ⊕ X) (l : List ((X × X) ⊕ X)) :
    quadraticWord (f :: l) = quadraticWord [f] * quadraticWord l := by
  simp [quadraticWord]

private theorem quadraticWord_eq (l : List ((X × X) ⊕ X)) :
    quadraticWord l = FreeGroup.mk (l.flatMap letters) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [List.flatMap_cons, ← FreeGroup.mul_mk, ← ih, quadraticWord_cons]
    congr 1
    rcases f with ⟨a, b⟩ | c
    · simpa [quadraticWord] using by rfl
    · simpa [quadraticWord, pow_two] using by rfl

private theorem mem_letters {f : (X × X) ⊕ X} {p : X × Bool} (h : p ∈ letters f) :
    p.1 ∈ generators f := by
  rcases f with ⟨a, b⟩ | c <;>
    simp only [letters, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;> simp [generators]

private theorem isReduced {l : List ((X × X) ⊕ X)} (h : (l.flatMap generators).Nodup) :
    FreeGroup.IsReduced (l.flatMap letters) := by
  induction l with
  | nil => exact FreeGroup.IsReduced.nil
  | cons f l ih =>
    rw [List.flatMap_cons, List.nodup_append] at h
    rw [List.flatMap_cons]
    refine List.isChain_append.2 ⟨?_, ih h.2.1, fun p hp q hq hpq => ?_⟩
    · rcases f with ⟨a, b⟩ | c
      · have hab : a ≠ b := by simpa [generators] using h.1
        simp [letters, hab, hab.symm]
      · simp [letters]
    · obtain ⟨f', hf', hq'⟩ := List.mem_flatMap.1 (List.mem_of_mem_head? hq)
      exact absurd hpq (h.2.2 _ (mem_letters (List.mem_of_mem_getLast? hp)) _
        (List.mem_flatMap.2 ⟨f', hf', mem_letters hq'⟩))

/-- Property. If the factors use every generator once, every generator occurs exactly twice in their
word, counted with its inverse: the word is quadratic in all the generators. -/
theorem count_eq_two [DecidableEq X] {l : List ((X × X) ⊕ X)}
    (h : UsesEachGeneratorOnce l) (x : X) :
    ((quadraticWord l).toWord.map Prod.fst).count x = 2 := by
  have h₁ : (quadraticWord l).toWord = l.flatMap letters := by
    rw [quadraticWord_eq, FreeGroup.toWord_mk, (isReduced h.1).reduce_eq]
  have h₂ (l : List ((X × X) ⊕ X)) : ((l.flatMap letters).map Prod.fst).count x =
      2 * (l.flatMap generators).count x := by
    induction l with
    | nil => rfl
    | cons f l ih =>
      rw [List.flatMap_cons, List.map_append, List.count_append, ih, List.flatMap_cons,
        List.count_append, mul_add]
      congr 1
      rcases f with ⟨a, b⟩ | c <;> simp [letters, generators, List.count_cons] <;> split_ifs <;> rfl
  have h₃ : x ∈ l.flatMap generators := by
    rcases h.2 x with h | ⟨y, h | h⟩ <;> exact List.mem_flatMap.2 ⟨_, h, by simp [generators]⟩
  have h₄ : (l.flatMap generators).count x = 1 := List.count_eq_one_of_mem h.1 h₃
  rw [h₁, h₂, h₄]

/-- Property. A quadratic word in standard form is a product of commutators, and its surface is
orientable, exactly when it has no square among its factors. -/
theorem mem_commutator_iff (l : List ((X × X) ⊕ X)) :
    quadraticWord l ∈ commutator (FreeGroup X) ↔ ∀ c, .inr c ∉ l := by
  let φ : FreeGroup X →* Multiplicative ℤ := FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  constructor
  · intro h c hcl
    have h₁ : φ (quadraticWord l) = 1 := Abelianization.commutator_subset_ker φ h
    have h₂ : ∀ m : List ((X × X) ⊕ X), 0 ≤ Multiplicative.toAdd (φ (quadraticWord m)) ∧
        (.inr c ∈ m → 0 < Multiplicative.toAdd (φ (quadraticWord m))) := by
      intro m
      induction m with
      | nil => simp [quadraticWord]
      | cons f m ih =>
        rw [quadraticWord_cons, map_mul, toAdd_mul]
        rcases f with ⟨a, b⟩ | d
        · have hc : φ (quadraticWord [.inl (a, b)]) = 1 := by
            simp [quadraticWord, commutatorElement_def]
          simpa [hc] using ih
        · have hs : φ (quadraticWord [.inr d]) = Multiplicative.ofAdd 2 := by
            simp [quadraticWord, φ, ← ofAdd_nsmul]
          rw [hs, toAdd_ofAdd]
          exact ⟨by linarith [ih.1], fun _ => by linarith [ih.1]⟩
    exact absurd (congrArg Multiplicative.toAdd h₁) ((h₂ l).2 hcl).ne'
  · intro h
    refine Subgroup.list_prod_mem _ fun w hw => ?_
    obtain ⟨⟨a, b⟩ | c, hf, rfl⟩ := List.mem_map.1 hw
    · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    · exact absurd hf (h c)

/-- Example. The relator of the closed orientable surface of genus `g` is the word of `g`
commutators, which use every generator once. -/
theorem surface_relator (g : ℕ) :
    UsesEachGeneratorOnce (List.ofFn fun i : Fin g => .inl (Sum.inl i, Sum.inr i)) ∧
      quadraticWord (List.ofFn fun i : Fin g => .inl (Sum.inl i, Sum.inr i)) =
        SurfaceGroup.relator g := by
  refine ⟨⟨List.nodup_flatMap.2 ⟨fun f hf => ?_, ?_⟩, fun x => .inr ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hf
    simp
  · refine List.pairwise_ofFn.2 fun i j hij => ?_
    simp [Function.onFun, hij.ne']
  · rcases x with i | i
    · exact ⟨.inr i, .inl <| (List.mem_ofFn' _ _).2 ⟨i, rfl⟩⟩
    · exact ⟨.inl i, .inr <| (List.mem_ofFn' _ _).2 ⟨i, rfl⟩⟩
  · rw [quadraticWord, List.map_ofFn]
    rfl

/-- Example. The relator `a b a⁻¹ b` of the Klein bottle is quadratic but not in standard form. An
automorphism of the free group carries it to the product of the squares of the two generators. -/
theorem klein_bottle : UsesEachGeneratorOnce [.inr (0 : Fin 2), .inr 1] ∧
    ∃ α : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2),
      α (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1) =
        quadraticWord [.inr 0, .inr 1] := by
  let x : FreeGroup (Fin 2) := FreeGroup.of 0
  let y : FreeGroup (Fin 2) := FreeGroup.of 1
  refine ⟨by simp [UsesEachGeneratorOnce, Fin.forall_fin_two],
    MonoidHom.toMulEquiv (FreeGroup.lift ![x * y⁻¹ * x⁻¹, x * y])
      (FreeGroup.lift ![x * y, y⁻¹ * x⁻¹ * y]) ?_ ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [x, y, mul_assoc]
  · ext i
    fin_cases i <;> simp [x, y, mul_assoc]
  · simp [x, y, quadraticWord, pow_two, mul_assoc]

/-- Non-example. No generator may be used twice, in one factor or in two, and none left out. -/
theorem not_usesEachGeneratorOnce :
    ¬ UsesEachGeneratorOnce [.inr (0 : Fin 1), .inr 0] ∧
      ¬ UsesEachGeneratorOnce [.inl ((0 : Fin 1), 0)] ∧
      ¬ UsesEachGeneratorOnce [.inr (0 : Fin 2)] := by
  simp [UsesEachGeneratorOnce]

end Published3.QuadraticWord.Sanity
