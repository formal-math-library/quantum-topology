import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open


namespace JacobiDiagram.OpenWidening.Labels

open JacobiDiagram

theorem tripod_id_legs_card : (tripod (id : Fin 3 → Fin 3)).legs.card = 3 := by
  decide

theorem orientationReversal_tripod_id :
    JacobiAlgebra.orientationReversal ℚ (Fin 3)
        (RingQuot.mkAlgHom ℚ (AlgRel ℚ (Fin 3)) (FreeAlgebra.ι ℚ (tripod id))) =
      -RingQuot.mkAlgHom ℚ (AlgRel ℚ (Fin 3)) (FreeAlgebra.ι ℚ (tripod id)) := by
  simp only [JacobiAlgebra.orientationReversal, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  rw [tripod_id_legs_card, show ((-1 : ℚ) ^ 3) = -1 by norm_num, neg_one_smul]

theorem labels_not_unit :
    ¬ Nonempty (Fin 3 ≃ Unit) ∧ HalfEdge.leg (0 : Fin 3) 0 ∈ (tripod (id : Fin 3 → Fin 3)).ends ∧
      HalfEdge.leg (1 : Fin 3) 1 ∈ (tripod (id : Fin 3 → Fin 3)).ends ∧ (0 : Fin 3) ≠ 1 := by
  refine ⟨fun ⟨e⟩ => absurd (Fintype.card_congr e) (by simp), by decide, by decide, by decide⟩

open Classical in
def vertexFree (L : Type*) : JacobiAlgebra ℚ L →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ fun D : JacobiDiagram (.twist 0) L =>
    if (D.ends.filter (·.isInner)).card = 0 then (1 : ℚ) else 0, by
    have hc : ∀ {σ : Equiv.Perm (HalfEdge (.twist 0) L)} {D D' : JacobiDiagram (.twist 0) L},
        IsRelabel σ D D' → (∀ e, (σ e).isInner = e.isInner) →
          (D'.ends.filter (·.isInner)).card = (D.ends.filter (·.isInner)).card := by
      intro σ D D' h hi
      have hm : ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun e => by
        rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]
      have : D'.ends.filter (·.isInner) = (D.ends.filter (·.isInner)).map σ.toEmbedding := by
        ext e; obtain ⟨e, rfl⟩ := σ.surjective e
        simp only [Finset.mem_map_equiv, Finset.mem_filter, Equiv.symm_apply_apply, hm, hi]
      rw [this, Finset.card_map]
    have hsw : ∀ (u w : ℕ) (k k' : Fin 3) (e : HalfEdge (.twist 0) L),
        (Equiv.swap (HalfEdge.inner u k) (.inner w k') e).isInner = e.isInner := by
      intro u w k k' e; rw [Equiv.swap_apply_def]
      split_ifs with h1 h2 <;> (try subst h1) <;> (try subst h2) <;> rfl
    have hne : ∀ {D : JacobiDiagram (.twist 0) L} {v : ℕ}, HalfEdge.inner v 0 ∈ D.ends →
        (D.ends.filter (·.isInner)).card ≠ 0 := fun hv =>
      Finset.card_ne_zero.2 ⟨_, Finset.mem_filter.2 ⟨hv, rfl⟩⟩
    intro a b h
    induction h with
    | @union D E F h =>
      have hF : F.ends.filter (·.isInner) =
          D.ends.filter (·.isInner) ∪ E.ends.filter (·.isInner) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_union, h.2.1, or_and_right]
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
        hF, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h.1)]
      split_ifs <;> first | omega | simp
    | @empty D h =>
      rw [FreeAlgebra.lift_ι_apply, map_one, h]
      simp
    | @relator r h =>
      rw [map_zero]
      cases h with
      | @iso D D' hD =>
        obtain ⟨σ, hσ, hv, hlg, -⟩ := hD
        simp only [map_sub, Finsupp.linearCombination_single, one_smul,
          FreeAlgebra.lift_ι_apply]
        rw [hc hσ ?_, sub_self]
        rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
        · obtain ⟨w, r, hw⟩ := hv v; rw [hw]; rfl
        · obtain ⟨m, hm⟩ := hlg y n; rw [hm]; rfl
        · exact j.elim Fin.elim0 Fin.elim0
      | @as D D' _ hD =>
        obtain ⟨v, hv, hσ⟩ := hD
        simp only [map_add, Finsupp.linearCombination_single, one_smul,
          FreeAlgebra.lift_ι_apply]
        rw [hc hσ (hsw v v 1 2), if_neg (hne hv), add_zero]
      | @ihx D₁ D₂ D₃ _ hD =>
        obtain ⟨u, w, huw, hp, h₂, h₃⟩ := hD
        simp only [map_add, Finsupp.linearCombination_single, one_smul,
          FreeAlgebra.lift_ι_apply]
        have hi : ∀ e : HalfEdge (.twist 0) L, ((Equiv.swap (HalfEdge.inner u 1) (.inner u 2) *
            Equiv.swap (HalfEdge.inner u 2) (.inner w 1) : Equiv.Perm (HalfEdge (.twist 0) L))
              e).isInner = e.isInner := fun e => by
          rw [Equiv.Perm.mul_apply, hsw, hsw]
        have hu : HalfEdge.inner u 0 ∈ D₁.ends := by
          by_contra hn
          have h1 := (D₁.pair_eq_self _).2 hn
          rw [hp] at h1
          injection h1 with h1
          exact huw h1.symm
        rw [hc h₃ hi, hc h₂ hi, if_neg (hne hu), add_zero, add_zero]
      | @stu S T U hS =>
        obtain ⟨v, j, -⟩ := hS
        exact j.elim Fin.elim0 Fin.elim0⟩

def strutBool : JacobiDiagram (.twist 0) Bool where
  ends := {.leg false 0, .leg true 0}
  pair
    | .leg false 0 => .leg true 0
    | .leg true 0 => .leg false 0
    | e => e
  pair_pair := by rintro (_ | ⟨_ | _, _ | n⟩ | _) <;> rfl
  pair_eq_self := by rintro (⟨v, k⟩ | ⟨_ | _, _ | n⟩ | ⟨j, t⟩) <;> simp
  inner_mem := by simp

theorem orientationReversal_strutBool :
    RingQuot.mkAlgHom ℚ (AlgRel ℚ Bool) (FreeAlgebra.ι ℚ strutBool) ≠ 0 ∧
      JacobiAlgebra.orientationReversal ℚ Bool
          (RingQuot.mkAlgHom ℚ (AlgRel ℚ Bool) (FreeAlgebra.ι ℚ strutBool)) =
        RingQuot.mkAlgHom ℚ (AlgRel ℚ Bool) (FreeAlgebra.ι ℚ strutBool) := by
  refine ⟨fun h0 => ?_, ?_⟩
  · have h1 := congrArg (vertexFree Bool) h0
    rw [map_zero] at h1
    simp only [vertexFree, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply] at h1
    rw [if_pos (by decide)] at h1
    exact one_ne_zero h1
  · simp only [JacobiAlgebra.orientationReversal, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply]
    rw [show strutBool.legs.card = 2 by decide, neg_one_sq, one_smul]

theorem strutBool_labels_not_unit :
    ¬ Nonempty (Bool ≃ Unit) ∧ HalfEdge.leg false 0 ∈ strutBool.ends ∧
      HalfEdge.leg true 0 ∈ strutBool.ends ∧ false ≠ true :=
  ⟨fun ⟨e⟩ => absurd (Fintype.card_congr e) (by simp), by decide, by decide, by decide⟩

theorem orientationReversal_strut_unit :
    JacobiAlgebra.orientationReversal ℚ Unit
        (RingQuot.mkAlgHom ℚ (AlgRel ℚ Unit) (FreeAlgebra.ι ℚ strut)) =
      RingQuot.mkAlgHom ℚ (AlgRel ℚ Unit) (FreeAlgebra.ι ℚ strut) := by
  simp only [JacobiAlgebra.orientationReversal, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  rw [show strut.legs.card = 2 by decide, neg_one_sq, one_smul]

end JacobiDiagram.OpenWidening.Labels
