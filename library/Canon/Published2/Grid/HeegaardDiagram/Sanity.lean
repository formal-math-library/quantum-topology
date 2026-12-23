/-
Tests for the Heegaard diagram of a grid diagram.
-/
import Canon.Lemmas.SymmetricProduct.Topology
import Canon.Published2.Grid.HeegaardDiagram

/-!
# Tests for the Heegaard diagram of a grid diagram

* Its genus is one, and it has `n` basepoints and `n` circles of each family.
* Its generators are the `n!` permutations.
* With the black dots it is a Heegaard diagram with `2n` basepoints: they lie off the circles, are
  no white dots, and every piece of the torus without the circles of a family holds one of them.
* Example: the circles and the basepoints of the diagrams of grid number two.
-/

namespace Published2.ToroidalGrid.Sanity

open HeegaardFloer FloerAnalysis TorusArcs Set

variable {n : ℕ} [NeZero n] (G : Grid.Diagram n)

/-- The diagram has genus one, `n` basepoints and `n` circles of each family. -/
theorem torusDiagram_numbers :
    (torusDiagram G).genus = 1 ∧ (torusDiagram G).k = n ∧ (torusDiagram G).d = n :=
  ⟨rfl, rfl, rfl⟩

/-- The generator of a permutation `σ` of the circles: the point common to the horizontal circle `j`
and the vertical circle `σ j`, for every `j`. -/
noncomputable def generator (σ : Equiv.Perm (Fin n)) : (torusDiagram G).Generator :=
  ⟨SymmetricProductSpace.mk fun j => point n (σ j) j,
    ⟨_, fun j => ⟨Circle.exp (2 * Real.pi * σ j / n), rfl⟩, rfl⟩,
    ⟨fun i => point n i (σ.symm i), fun i => ⟨Circle.exp (2 * Real.pi * σ.symm i / n), rfl⟩,
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, funext fun j =>
        congrArg (fun k : Fin n => point n (σ j) k) (σ.symm_apply_apply j).symm⟩⟩⟩

/-- The generators are the permutations, one for every bijection between the two families of
circles; there are `n!` of them. -/
theorem card_generator : Nat.card (torusDiagram G).Generator = n.factorial := by
  have h : Function.Bijective (generator G) := by
    constructor
    · intro σ τ h
      obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (congrArg Subtype.val h)
      refine Equiv.ext fun j => ?_
      have h₁ := congrFun hρ j
      have h₂ : j = ρ j := exp_injective n (congrArg Prod.snd h₁)
      have h₃ : τ j = σ (ρ j) := exp_injective n (congrArg Prod.fst h₁)
      rw [h₃, ← h₂]
    · rintro ⟨_, ⟨p, hp, rfl⟩, q, hq, h⟩
      obtain ⟨ρ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
      refine ⟨ρ, Subtype.ext (congrArg SymmetricProductSpace.mk (funext fun j => ?_))⟩
      obtain ⟨u, hu⟩ := hp j
      obtain ⟨v, hv⟩ := hq (ρ j)
      have h₁ := congrArg Prod.fst hv
      have h₂ := congrArg Prod.snd hu
      exact Prod.ext h₁ h₂
  rw [← Nat.card_congr (Equiv.ofBijective _ h), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

/-- The black dots lie off the circles, and each component of the torus without the circles of one
family holds exactly one of them, as it holds exactly one white dot. -/
theorem existsUnique_blackDot :
    (∀ m, blackDot G m ∉ (⋃ i, range ((torusDiagram G).lower i)) ∪
      ⋃ j, range ((torusDiagram G).upper j)) ∧
    (∀ p ∉ ⋃ i, range ((torusDiagram G).lower i),
      ∃! m, blackDot G m ∈ connectedComponentIn (⋃ i, range ((torusDiagram G).lower i))ᶜ p) ∧
    ∀ p ∉ ⋃ j, range ((torusDiagram G).upper j),
      ∃! m, blackDot G m ∈ connectedComponentIn (⋃ j, range ((torusDiagram G).upper j))ᶜ p := by
  refine ⟨fun m h => ?_, fun _ hp => existsUnique_snd G.X (fun m => middle_mem_arc (G.X m)) hp,
    fun _ hp => existsUnique_fst (Equiv.refl _) (w := blackDot G) middle_mem_arc hp⟩
  rcases h with h | h <;> obtain ⟨j, u, h⟩ := Set.mem_iUnion.1 h
  · exact exp_ne_middle j (G.X m) (congrArg Prod.snd h)
  · exact exp_ne_middle j m (congrArg Prod.fst h)

/-- Example. In a diagram of grid number two the second circle `α` is the circle `v = -1` of the
torus, the second circle `β` is the circle `u = -1`, and the basepoint in the column `i` has second
coordinate `i` or `-i` when the `O` of this column lies in the lower or in the upper row. -/
theorem torusDiagram_two (G : Grid.Diagram 2) (u : Circle) (i : Fin 2) :
    (torusDiagram G).lower (1 : Fin 2) u = AngleTorus.mk u (-1) ∧
      (torusDiagram G).upper (1 : Fin 2) u = AngleTorus.mk (-1) u ∧
      (((torusDiagram G).w i : AngleTorus).2 : ℂ) = (-1) ^ (G.O i : ℕ) * Complex.I := by
  have h : Circle.exp (2 * Real.pi * (1 : Fin 2) / (2 : ℕ)) = -1 :=
    Circle.ext (by simp [Circle.coe_exp])
  refine ⟨congrArg (AngleTorus.mk u) h, congrArg (AngleTorus.mk · u) h, ?_⟩
  have h₁ : ((2 * Real.pi * (G.O i + 1 / 2) / (2 : ℕ) : ℝ) : ℂ) * Complex.I =
      (G.O i : ℕ) * (Real.pi * Complex.I) + Real.pi / 2 * Complex.I := by push_cast; ring
  refine (Circle.coe_exp _).trans ?_
  rw [h₁, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    Complex.exp_pi_div_two_mul_I]

end Published2.ToroidalGrid.Sanity
