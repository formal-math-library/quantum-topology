/-
Tests for the length, the projection and the simple elements of a dual Artin group.
-/
import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.Published3.Coxeter.DualArtin

/-!
# Tests for dual Artin groups

* Generators have length `1` and are mapped to their reflections.
* The simple element over `u` is mapped to `u` and has the reflection length of `u` as its length.
  It can be computed from every shortest factorisation, and simple elements are multiplicative where
  lengths add up.
* In the symmetric group of three letters: the values at a transposition and at a 3-cycle.
-/

namespace Published3.DualArtinSanity

open GarsideBaxter Published3.DualArtin Equiv

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {w : W}

/-- Value. Generators have length `1`. -/
theorem length_of (r : IntervalReflection cs w) :
    length cs w (DualArtinGroup.of cs w r) = Multiplicative.ofAdd 1 :=
  PresentedGroup.toGroup.of _

/-- Value. The generator of a reflection is mapped to it. -/
theorem projection_of (r : IntervalReflection cs w) :
    projection cs w (DualArtinGroup.of cs w r) = r.1 :=
  PresentedGroup.toGroup.of _

/-- A simple element is the product of the generators in some shortest factorisation. -/
theorem exists_simple_eq (u : reflectionInterval cs w) : ∃ l : List (IntervalReflection cs w),
    simple u = (l.map (DualArtinGroup.of cs w)).prod ∧ intervalWordProd cs l = u ∧
      l.length = reflectionLength cs u.1 :=
  ⟨_, rfl, (exists_factorization u.2).choose_spec⟩

/-- Property. The simple element over `u` is mapped to `u`. -/
theorem projection_simple (u : reflectionInterval cs w) : projection cs w (simple u) = u := by
  obtain ⟨l, hl, h, -⟩ := exists_simple_eq u
  rw [hl, map_list_prod, List.map_map, ← h, intervalWordProd]
  exact congrArg List.prod (List.map_congr_left fun r _ => projection_of r)

/-- Property. The length of a simple element is the reflection length of its image. -/
theorem length_simple (u : reflectionInterval cs w) :
    length cs w (simple u) = Multiplicative.ofAdd (reflectionLength cs u.1 : ℤ) := by
  obtain ⟨l, hl, -, h⟩ := exists_simple_eq u
  have h' : l.map (length cs w ∘ DualArtinGroup.of cs w) = l.map fun _ => Multiplicative.ofAdd 1 :=
    List.map_congr_left fun r _ => length_of r
  rw [hl, map_list_prod, List.map_map, ← h, h']
  simp [← ofAdd_nsmul]

/-- Property. Every shortest factorisation of `u` gives the simple element over `u`. -/
theorem simple_eq (u : reflectionInterval cs w) (l : List (IntervalReflection cs w))
    (h : intervalWordProd cs l = u) (hl : l.length = reflectionLength cs u.1) :
    simple u = (l.map (DualArtinGroup.of cs w)).prod := by
  obtain ⟨l', e, h', hl'⟩ := exists_simple_eq u
  rw [e]
  exact DualArtinGroup.prod_of_eq cs (h'.trans h.symm) (h' ▸ u.2) (by rw [h', hl'])
    (hl.trans hl'.symm)

/-- Property. Simple elements are multiplicative where the reflection lengths add up. -/
theorem simple_mul (u v uv : reflectionInterval cs w) (h : u.1 * v.1 = uv.1)
    (hl : reflectionLength cs u.1 + reflectionLength cs v.1 = reflectionLength cs uv.1) :
    simple u * simple v = simple uv := by
  obtain ⟨l, e, h₁, h₂⟩ := exists_simple_eq u
  obtain ⟨l', e', h₃, h₄⟩ := exists_simple_eq v
  rw [simple_eq uv (l ++ l'), List.map_append, List.prod_append, e, e']
  · rw [← h, ← h₁, ← h₃, intervalWordProd, List.map_append, List.prod_append]
    rfl
  · rw [List.length_append, h₂, h₄, hl]

/-- Value. The generator of the transposition in the symmetric group of two letters has length
`1`. -/
theorem length_swap (h : (Perm.coxeterSystem 1).IsReflection (swap 0 1)) :
    length (Perm.coxeterSystem 1) (swap 0 1) (DualArtinGroup.of _ _
      ⟨swap 0 1, h, self_mem_reflectionInterval _ _⟩) = Multiplicative.ofAdd 1 :=
  length_of _

/-- Value. The generator of a transposition below a 3-cycle is mapped to this transposition. -/
theorem projection_swap (h : (Perm.coxeterSystem 2).IsReflection (swap 0 1))
    (h' : swap 0 1 ∈ reflectionInterval (Perm.coxeterSystem 2) (swap 0 1 * swap 1 2)) :
    projection (Perm.coxeterSystem 2) (swap 0 1 * swap 1 2)
      (DualArtinGroup.of _ _ ⟨swap 0 1, h, h'⟩) = swap 0 1 :=
  projection_of _

/-- Value. The simple element over a 3-cycle is mapped to the 3-cycle. -/
theorem projection_simple_cycle : projection (Perm.coxeterSystem 2) (swap 0 1 * swap 1 2)
    (simple ⟨swap 0 1 * swap 1 2, self_mem_reflectionInterval _ _⟩) = swap 0 1 * swap 1 2 :=
  projection_simple _

end Published3.DualArtinSanity
