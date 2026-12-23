/-
The action of horizontal chord diagrams on noncommutative formal series.
-/
import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Lemmas.KashiwaraVergne.Associator

/-!
# The action of horizontal chord diagrams on formal series

The tangential derivations `t^{i,j}` of the algebra of noncommutative formal series in `n`
variables satisfy the relations of the horizontal chords on `n` strands.  So the algebra of
horizontal chord diagrams acts on these series, the chord between the strands `i` and `j` by
`t^{i,j}`.  Since `t^{i,j}` raises degrees, formal series of chord diagrams act as well.

## Main definitions

* `Published2.KashiwaraVergne.chordAction`: the action of horizontal chord diagrams.
* `Published2.KashiwaraVergne.chordSeriesAction`: the action of formal series of such diagrams.
-/

namespace Published2.KashiwaraVergne

open ChordDiagram KV

noncomputable section

variable (K : Type*) [Field K]

/-- The action of horizontal chord diagrams on `n` strands on the noncommutative formal series in
`n` variables: the homomorphism of algebras that sends the chord between the strands `i` and `j` to
the tangential derivation `t^{i,j}`, under which `x_i` goes to `[x_i, x_j]`, `x_j` to `[x_j, x_i]`
and every other variable to zero.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.9, alekseev-torossian-kashiwara-vergne-drinfeld-associators p.10
Convention: the source has the homomorphism of Lie algebras from `t_n` to the derivations of Lie series; the algebra of horizontal chord diagrams is the enveloping algebra of `t_n`, and it acts on all series, a product of diagrams by the composite in which the last factor acts first. -/
def chordAction (n : ℕ) : HorizontalAlgebra K n →ₐ[K] Module.End K (Ass K (Fin n)) :=
  HorizontalAlgebra.liftFamily (fun i j => tupleDer (infBraid K n i j))
    (fun i j => by rw [infBraid_comm])
    (fun i j l hij hil hjl => by
      rw [← tupleDer_add]
      exact (commute_tupleDer_infBraid_add hij hil hjl).eq)
    (fun i j l m _ _ hil him hjl hjm =>
      (commute_tupleDer_infBraid_of_disjoint hil him hjl hjm).eq)

variable {K}

/-- A combination of diagrams with `d` chords raises degrees by `d`. -/
theorem raisesDegreeBy_chordAction {n d : ℕ} {x : HorizontalAlgebra K n}
    (hx : x ∈ HorizontalAlgebra.gradedPart K n d) : Ass.RaisesDegreeBy d (chordAction K n x) := by
  induction hx using Submodule.span_induction with
  | zero =>
    rw [map_zero]
    exact Ass.raisesDegreeBy_zero d
  | add x y _ _ hx hy =>
    rw [map_add]
    exact hx.add hy
  | smul c x _ hx =>
    rw [map_smul]
    exact hx.smul c
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil =>
      rw [HorizontalAlgebra.ofWord_nil, map_one]
      exact Ass.raisesDegreeBy_one
    | cons c w ih =>
      obtain ⟨i, j, h, rfl⟩ := c.exists_eq_mk
      rw [HorizontalAlgebra.ofWord_cons, map_mul, List.length_cons, add_comm]
      refine Ass.RaisesDegreeBy.mul ?_ ih
      rw [← HorizontalAlgebra.chord, chordAction, HorizontalAlgebra.liftFamily_chord]
      exact Ass.raisesDegree_tupleDer _

/-- The action of formal series of horizontal chord diagrams on `n` strands on the noncommutative
formal series in `n` variables: the homomorphism of algebras that sends `D₀ + D₁ + D₂ + ⋯`, where
`D_d` is a combination of diagrams with `d` chords, to the operator `f ↦ D₀ f + D₁ f + D₂ f + ⋯`.
As `D_d` raises degrees by `d`, only the `D_d` with `d ≤ e` contribute to the part of degree `e`.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.10, alekseev-torossian-kashiwara-vergne-drinfeld-associators p.30
Convention: in the source the completed Lie algebra `t_n` and its group `T_n` act; here the completed algebra of horizontal chord diagrams, which contains both, acts on all series, a product of series of diagrams by the composite in which the last factor acts first. -/
def chordSeriesAction (n : ℕ) :
    GradedCompletion (HorizontalAlgebra.gradedPart K n) →ₐ[K] Module.End K (Ass K (Fin n)) :=
  AlgHom.ofLinearMap
    { toFun := fun x => Ass.opSum (PowerSeries.mapAlgHom (chordAction K n) x)
      map_add' := fun x y => LinearMap.ext fun f => by
        simp only [Ass.opSum_apply, LinearMap.add_apply, ← map_add]
        exact congrArg Ass.sum (funext fun d => by simp)
      map_smul' := fun c x => LinearMap.ext fun f => by
        simp only [Ass.opSum_apply, LinearMap.smul_apply, ← map_smul]
        exact congrArg Ass.sum (funext fun d => by simp) }
    (LinearMap.ext fun f => GradedCompletion.ext fun e => by
      refine (Ass.component_sum _ e).trans ((Finset.sum_eq_single 0 (fun d _ hd => ?_)
        fun h => absurd (Finset.mem_range.2 e.succ_pos) h).trans ?_)
      · simp [PowerSeries.coeff_one, hd]
      · simp)
    (fun x y => by
      have h : ∀ z : GradedCompletion (HorizontalAlgebra.gradedPart K n),
          Ass.IsGradedSeries (PowerSeries.mapAlgHom (chordAction K n) z) :=
        fun z d => raisesDegreeBy_chordAction (z.2 d)
      exact (congrArg Ass.opSum (map_mul _ _ _)).trans (Ass.opSum_mul (h x) (h y)))

end

end Published2.KashiwaraVergne
