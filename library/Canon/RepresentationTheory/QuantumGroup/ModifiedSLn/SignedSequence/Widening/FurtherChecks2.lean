import Canon.RepresentationTheory.QuantumGroup.ModifiedSLn.SignedSequence

namespace QuantumGroup.SignedSequenceFurtherChecks

open QuantumGroup

variable {ι : Type*}

/-- The length of a signed sequence is `m` exactly when the sequence is written
`(ε_1 i_1, …, ε_m i_m)` with `m` signs `ε_k ∈ ℤˣ` and `m` indices `i_k ∈ ι`: the base library's
`List.length` is the source's `‖i‖ = m`, the number of terms. Every signed sequence, the empty
one included (`m = 0`), has such a form. Width: `List.length` is defined on every list; on
`SignedSequence ι = List (ℤˣ × ι)` it is neither wider nor narrower than the source's `m`. The
choice of signs: `+ ↦ 1`, `- ↦ -1` in `ℤˣ`; the length does not depend on it.
Catalogue: qt-def-signed-sequence-its-weight-sum-and-its-length. -/
theorem length_eq_iff_eq_ofFn (s : SignedSequence ι) (m : ℕ) :
    List.length s = m ↔
      ∃ (ε : Fin m → ℤˣ) (i : Fin m → ι), s = List.ofFn fun k => (ε k, i k) := by
  constructor
  · rintro rfl
    exact ⟨fun k => (s.get k).1, fun k => (s.get k).2, (List.ofFn_get s).symm⟩
  · rintro ⟨ε, i, rfl⟩
    exact List.length_ofFn

/-- The value at an example: `‖(+a, -b)‖ = 2`, the number of terms of the sequence.
Catalogue: qt-def-signed-sequence-its-weight-sum-and-its-length. -/
theorem length_pair (a b : ι) :
    List.length ([((1 : ℤˣ), a), (-1, b)] : SignedSequence ι) = 2 := rfl

/-- The length of a concatenation `i j` is `‖i‖ + ‖j‖`, and prepending one term `±i` adds one:
the length counts terms, whatever their signs and indices.
Catalogue: qt-def-signed-sequence-its-weight-sum-and-its-length. -/
theorem length_append_cons (s t : SignedSequence ι) (ε : ℤˣ) (i : ι) :
    List.length (s ++ t) = List.length s + List.length t ∧
      List.length ((ε, i) :: s) = List.length s + 1 :=
  ⟨List.length_append, List.length_cons⟩

/-- The sign reversal `-i` has the length of `i`: the length does not see the signs.
Catalogue: qt-def-signed-sequence-its-weight-sum-and-its-length. -/
theorem length_neg (s : SignedSequence ι) : List.length s.neg = List.length s :=
  List.length_map _

/-- For a positive sequence the coefficients of the support sum `|i|` add up to `‖i‖`: there each
term `+i_k` puts `1` on `i_k`, so the length is read off the weight.
Catalogue: qt-def-signed-sequence-its-weight-sum-and-its-length. -/
theorem sum_supportSum_of_isPositive :
    ∀ s : SignedSequence ι, s.IsPositive →
      Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ) s.supportSum = (List.length s : ℤ)
  | [], _ => by simp [SignedSequence.supportSum]
  | p :: s, h => by
    have hp : p.1 = 1 := h p (List.mem_cons_self ..)
    have ih := sum_supportSum_of_isPositive s fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [SignedSequence.supportSum, List.map_cons, List.sum_cons, map_add,
      Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply, hp, List.length_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

end QuantumGroup.SignedSequenceFurtherChecks
