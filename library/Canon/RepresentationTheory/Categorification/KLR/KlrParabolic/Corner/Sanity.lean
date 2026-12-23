import Canon.RepresentationTheory.Categorification.KLR.KlrParabolic.Corner

noncomputable section

open QuiverHecke TensorProduct

namespace KLR.KlrParabolic.Corner.Sanity

open SimpleGraph

section Zero

variable {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k]

/-- The empty sequence lies in `Seq(0)`. -/
theorem mem_seq_zero : (fun a : Fin (0 : I →₀ ℕ).degree => (a.elim0 : I)) ∈ KLR.seq _ 0 := by
  have : IsEmpty (Fin (0 : I →₀ ℕ).degree) := ⟨fun a => a.elim0⟩
  change Finset.univ.val.map _ = _
  simp only [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero, map_zero]

/-- `1_∅` in the corner `R(0)`. -/
abbrev e0 : G.klrCorner k 0 :=
  ⟨Hull.gen _ _ ∅ (.idem fun a => a.elim0), gen_mem_klrCorner (.idem fun a => a.elim0) mem_seq_zero⟩

/-- `R(0) → k`, every generator `↦ 0` (so `1 ↦ 1`, `1_∅ ↦ 0`). -/
def psi0 : G.KlrHull k (0 : I →₀ ℕ).degree →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun _ => 0, by
    rintro x y (h | ⟨h, -⟩)
    · cases h with
      | idem ν ν' =>
        rw [if_pos (funext fun a => a.elim0)]
        simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_zero]
      | dot a => exact a.elim0
      | cross c => exact c.elim0
      | dot_comm a => exact a.elim0
      | quad c => exact c.elim0
      | far c => exact c.elim0
      | braid c => exact c.elim0
      | mixed c => exact c.elim0
    · exact absurd h (Set.notMem_empty _)⟩

/-- `psi0` kills every generator. -/
theorem psi0_gen (g : Gen I (0 : I →₀ ℕ).degree) : psi0 G k (Hull.gen _ _ ∅ g) = 0 := by
  rw [Hull.gen, psi0, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `psi0` kills `1_0`. -/
theorem psi0_klrUnit : psi0 G k (G.klrUnit k 0) = 0 := by
  rw [klrUnit_eq_sum, map_sum]
  exact Finset.sum_eq_zero fun g _ => psi0_gen G k _

end Zero

section OneVertex

/-- The one-vertex graph. -/
abbrev G₁ : SimpleGraph (Fin 1) := ⊥

/-- At one vertex every sequence of the right length lies in `Seq(ν)`. -/
theorem mem_seq_one (ν : Fin 1 →₀ ℕ) (i : Fin ν.degree → Fin 1) : i ∈ KLR.seq ν.degree ν := by
  change Finset.univ.val.map i = Finsupp.toMultiset ν
  obtain rfl : i = fun _ => 0 := Subsingleton.elim _ _
  rw [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin, eq_comm,
    Multiset.eq_replicate]
  exact ⟨(Finsupp.card_toMultiset ν).trans rfl, fun b _ => Subsingleton.elim _ _⟩

/-- The one-vertex weights: `2i + i = 3i`. -/
theorem single_two_add_one : Finsupp.single (0 : Fin 1) 2 + Finsupp.single 0 1 =
    Finsupp.single 0 3 := by
  rw [← Finsupp.single_add]

/-- The first strand of `NH₂`. -/
abbrev a₂ : Fin (Finsupp.single (0 : Fin 1) 2).degree :=
  ⟨0, by rw [Finsupp.degree_single]; omega⟩

/-- The strand of `NH₁`. -/
abbrev a₁ : Fin (Finsupp.single (0 : Fin 1) 1).degree :=
  ⟨0, by rw [Finsupp.degree_single]; omega⟩

end OneVertex

end KLR.KlrParabolic.Corner.Sanity
