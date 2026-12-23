import Canon.Topology.PiecewiseLinear.LabelledComplex

namespace LabelledComplexWidening.CompatibleIsomorphismDual

/-- The flip `Fin.rev` of the edge `Δ¹` is a combinatorial isomorphism of `Δ¹`, compatible with the
labellings from the edge labelled `0` to the edge labelled `1` for the duality `dual = Nat.succ`
(the flip reverses the edge, so its label goes to `succ 0 = 1`); and `Nat.succ` is not an
involution (`succ (succ 0) = 2 ≠ 0`), so the source's law `â̂ = a` fails at this instance.
Catalogue: qt-def-combinatorial-isomorphism-compatible-with-labellings. -/
theorem rev_isCompatibleIsomorphism_succ :
    LabelledSimplicialComplex.IsCompatibleIsomorphism Nat.succ
        ({ faces := {s : Finset (Fin 2) | s.Nonempty}
           isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ hb => hb⟩
           lt := (· < ·)
           exists_mem_of_lt := fun _ =>
             ⟨Finset.univ, Finset.univ_nonempty, Finset.mem_univ _, Finset.mem_univ _⟩
           irrefl := lt_irrefl
           trans := fun _ _ _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂
           total := fun _ _ _ _ _ _ h => lt_or_gt_of_ne h
           label := fun _ => 0 } : LabelledSimplicialComplex (Fin 2) ℕ)
        ({ faces := {s : Finset (Fin 2) | s.Nonempty}
           isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ hb => hb⟩
           lt := (· < ·)
           exists_mem_of_lt := fun _ =>
             ⟨Finset.univ, Finset.univ_nonempty, Finset.mem_univ _, Finset.mem_univ _⟩
           irrefl := lt_irrefl
           trans := fun _ _ _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂
           total := fun _ _ _ _ _ _ h => lt_or_gt_of_ne h
           label := fun _ => 1 } : LabelledSimplicialComplex (Fin 2) ℕ)
        Fin.rev ∧
      ¬ Function.Involutive Nat.succ := by
  refine ⟨⟨⟨fun _ hs => Finset.Nonempty.image hs _, fun _ _ _ _ h => Fin.rev_injective h,
      fun t ht => ⟨t.image Fin.rev, Finset.Nonempty.image ht _, ?_⟩⟩,
    fun _ _ h => ⟨fun h' => absurd h (lt_asymm (Fin.rev_lt_rev.1 h')), fun _ => rfl⟩⟩,
    fun h => Nat.succ_ne_zero _ (h 0)⟩
  rw [Finset.image_image, show (Fin.rev ∘ Fin.rev : Fin 2 → Fin 2) = id from funext Fin.rev_rev,
    Finset.image_id]

/-- The printed case: for the involution `!` of `Bool` the flip `Fin.rev` of `Δ¹` is compatible
with the labellings from the edge labelled `false` to the edge labelled `true`.
Catalogue: qt-def-combinatorial-isomorphism-compatible-with-labellings. -/
theorem rev_isCompatibleIsomorphism_not :
    Function.Involutive (!·) ∧
      LabelledSimplicialComplex.IsCompatibleIsomorphism (!·)
        ({ faces := {s : Finset (Fin 2) | s.Nonempty}
           isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ hb => hb⟩
           lt := (· < ·)
           exists_mem_of_lt := fun _ =>
             ⟨Finset.univ, Finset.univ_nonempty, Finset.mem_univ _, Finset.mem_univ _⟩
           irrefl := lt_irrefl
           trans := fun _ _ _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂
           total := fun _ _ _ _ _ _ h => lt_or_gt_of_ne h
           label := fun _ => false } : LabelledSimplicialComplex (Fin 2) Bool)
        ({ faces := {s : Finset (Fin 2) | s.Nonempty}
           isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ hb => hb⟩
           lt := (· < ·)
           exists_mem_of_lt := fun _ =>
             ⟨Finset.univ, Finset.univ_nonempty, Finset.mem_univ _, Finset.mem_univ _⟩
           irrefl := lt_irrefl
           trans := fun _ _ _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂
           total := fun _ _ _ _ _ _ h => lt_or_gt_of_ne h
           label := fun _ => true } : LabelledSimplicialComplex (Fin 2) Bool)
        Fin.rev := by
  refine ⟨Bool.not_not,
    ⟨fun _ hs => Finset.Nonempty.image hs _, fun _ _ _ _ h => Fin.rev_injective h,
      fun t ht => ⟨t.image Fin.rev, Finset.Nonempty.image ht _, ?_⟩⟩,
    fun _ _ h => ⟨fun h' => absurd h (lt_asymm (Fin.rev_lt_rev.1 h')), fun _ => rfl⟩⟩
  rw [Finset.image_image, show (Fin.rev ∘ Fin.rev : Fin 2 → Fin 2) = id from funext Fin.rev_rev,
    Finset.image_id]

end LabelledComplexWidening.CompatibleIsomorphismDual
