import Canon.Published.Skein.ThetaGraph
import Canon.Skein.Graph.TensorEvaluation

/-!
# Tests for the theta graph

The theta graph with `n` edges has two vertices, an `n`-valent source and an `n`-valent sink. For
`n = 3` these are the two trivalent vertices and the three edges of the theta graph in the narrow
sense, and for `n = 1` the graph is a single edge. The contraction of the alternating tensors at the
two vertices is `n!`, the value at `q = 1` of the bracket of the theta graph.
-/

namespace Published.Skein

namespace ThetaGraphSanity

universe u v

open scoped MatrixGroups Nat

open _root_.Skein _root_.Skein.SikoraGraph

variable {n : ℕ}

/-- The vertex `false` is an `n`-valent source: `n` edges begin there and none ends there. -/
theorem isSource_thetaGraph : (thetaGraph n).IsSource n false := by
  refine ⟨?_, nofun⟩
  change Set.ncard {_e : Fin n | false = false} = n
  simp

/-- The vertex `true` is an `n`-valent sink: `n` edges end there and none begins there. -/
theorem isSink_thetaGraph : (thetaGraph n).IsSink n true := by
  refine ⟨?_, nofun⟩
  change Set.ncard {_e : Fin n | true = true} = n
  simp

/-- All vertices of the theta graph with `n` edges are `n`-valent sources and sinks. -/
theorem isGn_thetaGraph : (thetaGraph n).IsGn n
  | false => Or.inl isSource_thetaGraph
  | true => Or.inr isSink_thetaGraph

/-- Every edge has the same number at the source and at the sink. -/
theorem incidenceIndex_thetaGraph (e : (thetaGraph n).E) :
    (thetaGraph n).incidenceIndex (e, false) = (thetaGraph n).incidenceIndex (e, true) :=
  rfl

/-- With `n ≥ 1` edges the source is not a sink. -/
theorem not_isSink_false (hn : n ≠ 0) (m : ℕ) : ¬ (thetaGraph n).IsSink m false :=
  fun h => h.2 ⟨0, Nat.pos_of_ne_zero hn⟩ rfl

/-- The theta graph with three edges has two vertices, three edges and no loop. -/
theorem natCard_thetaGraph_three : Nat.card (thetaGraph 3).V = 2 ∧ Nat.card (thetaGraph 3).E = 3 ∧
    Nat.card (thetaGraph 3).L = 0 :=
  ⟨(Nat.card_eq_fintype_card (α := Bool)).trans rfl, Nat.card_fin 3,
    Nat.card_of_isEmpty (α := Empty)⟩

/-- The theta graph with one edge is the interval, from its source to its sink. -/
theorem exists_iso_interval : ∃ e : Iso (thetaGraph 1) interval, e.V = Equiv.refl Bool :=
  ⟨⟨Equiv.refl Bool, Equiv.ofUnique (Fin 1) Unit, Equiv.refl Empty, fun _ => rfl, fun _ => rfl,
    fun ⟨i, _⟩ => (congrArg (· + 1) (Fin.val_eq_zero i)).symm⟩, rfl⟩

open scoped Classical in
/-- The tensor at either vertex is the alternating tensor `∑ σ, ε(σ) e_{σ 1} ⊗ ⋯ ⊗ e_{σ n}`, or its
dual, with the factors in the order of the edges. -/
theorem vertexTensor_thetaGraph (R : Type v) [CommRing R] (b : Bool)
    (f : (thetaGraph n).E × Bool → Fin n) :
    (thetaGraph n).vertexTensor R n b f = ∑ σ : Equiv.Perm (Fin n),
      if (fun i : Fin n => f (i, b)) = σ then ((Equiv.Perm.sign σ : ℤ) : R) else 0 := by
  have hv (e : Fin n) (c : Bool) : (thetaGraph n).vertexOf (e, c) = c := by cases c <;> rfl
  have h1 (c : Bool) (hc : c ≠ b) : ¬ ∃ e, (thetaGraph n).vertexOf (e, c) = b :=
    fun ⟨e, he⟩ => hc ((hv e c).symm.trans he)
  have h2 : (if ∃ e, (thetaGraph n).vertexOf (e, b) = b then ∑ σ : Equiv.Perm (Fin n),
      if ∀ e, (thetaGraph n).vertexOf (e, b) = b → ∃ k : Fin n,
        (thetaGraph n).incidenceIndex (e, b) = k + 1 ∧ f (e, b) = σ k
      then ((Equiv.Perm.sign σ : ℤ) : R) else 0 else 1) = ∑ σ : Equiv.Perm (Fin n),
      if (fun i : Fin n => f (i, b)) = σ then ((Equiv.Perm.sign σ : ℤ) : R) else 0 := by
    by_cases hn : ∃ e, (thetaGraph n).vertexOf (e, b) = b
    · rw [if_pos hn]
      refine Finset.sum_congr rfl fun σ _ => if_congr ?_ rfl rfl
      refine ⟨fun h => funext fun i => ?_, fun h i _ => ⟨i, rfl, congrFun h i⟩⟩
      obtain ⟨k, hk, hf⟩ := h i (hv i b)
      obtain rfl : i = k := Fin.ext (Nat.succ_injective hk)
      exact hf
    · have : IsEmpty (Fin n) := ⟨fun i => hn ⟨i, hv i b⟩⟩
      rw [if_neg hn, Fintype.sum_unique, if_pos (Subsingleton.elim _ _)]
      simp
  unfold vertexTensor
  rw [← h2]
  refine Fintype.prod_eq_single b fun c hc => if_neg (h1 c hc)

/-- The value of the theta graph with `n` edges under the trivial representation of a group in
`SL(n, R)` is `n!`: the alternating tensor is contracted with its dual. -/
theorem tensorEval_thetaGraph (G : Type u) [Group G] (R : Type v) [CommRing R] :
    LabelledGraphRep.tensorEval (1 : G →* SL(n, R))
      ⟨thetaGraph n, isGn_thetaGraph, ⟨fun _ => 1, Empty.elim⟩⟩ = (n ! : R) := by
  classical
  let A : (Fin n → Fin n) → R := fun g => ∑ σ : Equiv.Perm (Fin n),
    if g = σ then ((Equiv.Perm.sign σ : ℤ) : R) else 0
  have hA (σ : Equiv.Perm (Fin n)) : A σ = ((Equiv.Perm.sign σ : ℤ) : R) := by
    refine (Fintype.sum_eq_single σ fun τ hτ => if_neg fun h => hτ ?_).trans (if_pos rfl)
    exact (DFunLike.coe_injective h).symm
  have hA' (g : Fin n → Fin n) (hg : g ∉ Set.range fun σ : Equiv.Perm (Fin n) => ⇑σ) : A g = 0 :=
    Finset.sum_eq_zero fun σ _ => if_neg fun h => hg ⟨σ, h.symm⟩
  have hF (g : Fin n → Fin n) : A g * A g = (∏ᶠ e : Fin n,
      (1 : Matrix (Fin n) (Fin n) R) (g e) (g e)) *
        ∏ᶠ v : Bool, (thetaGraph n).vertexTensor R n v fun h => g h.1 := by
    simp only [Matrix.one_apply_eq, Finset.prod_const_one, one_mul, finprod_eq_prod_of_fintype,
      Fintype.prod_bool, vertexTensor_thetaGraph]
    rfl
  have hF' (f : Fin n × Bool → Fin n) (hf : f ∉ Set.range fun (g : Fin n → Fin n) h => g h.1) :
      (∏ᶠ e : Fin n, (1 : Matrix (Fin n) (Fin n) R) (f (e, true)) (f (e, false))) *
        ∏ᶠ v : Bool, (thetaGraph n).vertexTensor R n v f = 0 := by
    obtain ⟨e, he⟩ : ∃ e, f (e, true) ≠ f (e, false) := by
      by_contra! h
      refine hf ⟨fun e => f (e, false), funext fun ⟨e, b⟩ => ?_⟩
      cases b
      exacts [rfl, (h e).symm]
    have h0 : ∏ e : Fin n, (1 : Matrix (Fin n) (Fin n) R) (f (e, true)) (f (e, false)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (Matrix.one_apply_ne he)
    exact (congrArg (· * _) ((finprod_eq_prod_of_fintype _).trans h0)).trans (zero_mul _)
  change (∏ᶠ l : Empty, _) * ∑ᶠ f : Fin n × Bool → Fin n, (∏ᶠ e : Fin n,
    (1 : Matrix (Fin n) (Fin n) R) (f (e, true)) (f (e, false))) *
      ∏ᶠ v : Bool, (thetaGraph n).vertexTensor R n v f = _
  rw [finprod_of_isEmpty, one_mul, finsum_eq_sum_of_fintype,
    ← Fintype.sum_of_injective (fun (g : Fin n → Fin n) h => g h.1)
      (fun g g' h => funext fun e => congrFun h (e, false)) (fun g => A g * A g) _ hF' hF,
    ← Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin n) => ⇑σ) DFunLike.coe_injective
      (fun _ => (1 : R)) _ (fun g hg => by rw [hA' g hg, zero_mul]) fun σ => ?_]
  · simp [Fintype.card_perm]
  · rw [hA, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

end ThetaGraphSanity

end Published.Skein
