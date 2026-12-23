import Canon.Topology.Knot.Kontsevich.Wheeling.Basic

noncomputable section

namespace WheelingEnlargedExample

open JacobiDiagram (HalfEdge)

/-- The strut is boundary connected: each of its two half-edges is a leg. -/
theorem strut_isBoundaryConnected : JacobiDiagram.strut.IsBoundaryConnected := by
  intro e he
  refine ⟨e, ?_, Relation.ReflTransGen.refl⟩
  simp only [JacobiDiagram.strut, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> rfl

/-- Over a nontrivial ring the class of the strut in the algebra of open diagrams is not zero.
Sending a diagram without trivalent vertices to `1` and every other diagram to `0` is an algebra
map to the ground ring: disjoint union has no trivalent vertex exactly when neither factor has
one, the empty diagram has none, a renaming keeps trivalent vertices trivalent, the diagrams of an
AS or IHX relation all have a trivalent vertex, and there is no STU relation without feet. It
sends the strut to `1`. -/
theorem mk_strut_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R Unit) (FreeAlgebra.ι R JacobiDiagram.strut) ≠
      0 := by
  classical
  let P : JacobiDiagram (.twist 0) Unit → Prop := fun D => ∀ e ∈ D.ends, e.isInner = false
  let f : JacobiDiagram (.twist 0) Unit → R := fun D => if P D then 1 else 0
  have hmem : ∀ {σ : Equiv.Perm (HalfEdge (.twist 0) Unit)} {D D' : JacobiDiagram (.twist 0) Unit},
      JacobiDiagram.IsRelabel σ D D' → ∀ e, σ e ∈ D'.ends ↔ e ∈ D.ends := fun {σ D D'} h e => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]
  have hP : ∀ {σ : Equiv.Perm (HalfEdge (.twist 0) Unit)} {D D' : JacobiDiagram (.twist 0) Unit},
      JacobiDiagram.IsRelabel σ D D' → (∀ e, (σ e).isInner = e.isInner) → (P D' ↔ P D) := by
    intro σ D D' h hi
    constructor
    · intro hD' e he
      rw [← hi]
      exact hD' _ ((hmem h e).2 he)
    · intro hD e he
      obtain ⟨x, rfl⟩ := σ.surjective e
      rw [hi]
      exact hD _ ((hmem h x).1 he)
  have hnP : ∀ {D : JacobiDiagram (.twist 0) Unit} {v : ℕ} {k : Fin 3},
      HalfEdge.inner v k ∈ D.ends → ¬ P D := fun {D v k} h hD => by
    have := hD _ h
    simp [HalfEdge.isInner] at this
  have hfix : ∀ (inst : DecidableEq (HalfEdge (.twist 0) Unit)) (a b c : HalfEdge (.twist 0) Unit),
      c ≠ a → c ≠ b → @Equiv.swap _ inst a b c = c := fun inst a b c h1 h2 =>
    @Equiv.swap_apply_of_ne_of_ne _ inst a b c h1 h2
  obtain ⟨φ, hφ⟩ : ∃ φ : JacobiAlgebra R Unit →ₐ[R] R,
      ∀ D, φ (RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R Unit) (FreeAlgebra.ι R D)) = f D := by
    refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, ?_⟩, fun D => by
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]⟩
    intro a b h
    induction h with
    | @union D E F h =>
      have hF : P F ↔ P D ∧ P E := by
        constructor
        · intro hPF
          exact ⟨fun e he => hPF e ((h.2.1 e).2 (Or.inl he)),
            fun e he => hPF e ((h.2.1 e).2 (Or.inr he))⟩
        · rintro ⟨hD, hE⟩ e he
          rcases (h.2.1 e).1 he with he | he
          · exact hD e he
          · exact hE e he
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      by_cases hD : P D <;> by_cases hE : P E <;> simp [f, hF, hD, hE]
    | @empty D h =>
      have hD : P D := fun e he => by simp [h] at he
      simp only [FreeAlgebra.lift_ι_apply, map_one, f, if_pos hD]
    | @relator r h =>
      rw [map_zero]
      cases h with
      | @iso D D' hD =>
        obtain ⟨σ, hσ, hv, hlg, -⟩ := hD
        have hi : ∀ e, (σ e).isInner = e.isInner := by
          rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩)
          · obtain ⟨w, s, hw⟩ := hv v
            rw [hw]
            rfl
          · obtain ⟨m, hm⟩ := hlg y n
            rw [hm]
            rfl
          · exact j.elim Fin.elim0 Fin.elim0
        simp only [map_sub, Finsupp.linearCombination_single, one_smul, FreeAlgebra.lift_ι_apply]
        simp only [f, hP hσ hi, sub_self]
      | @as D D' _ hD =>
        obtain ⟨v, hv, hσ⟩ := hD
        have hv' : HalfEdge.inner v 0 ∈ D'.ends := by
          have := (hmem hσ (.inner v 0)).2 hv
          rwa [hfix _ (.inner v 1) (.inner v 2) (.inner v 0) (by simp) (by simp)] at this
        simp only [map_add, Finsupp.linearCombination_single, one_smul, FreeAlgebra.lift_ι_apply]
        simp only [f, if_neg (hnP hv), if_neg (hnP hv'), add_zero]
      | @ihx D₁ D₂ D₃ _ hD =>
        obtain ⟨u, w, huw, h₁, h₂, h₃⟩ := hD
        have hu1 : HalfEdge.inner u 0 ∈ D₁.ends := by
          by_contra hc
          exact huw (HalfEdge.inner.inj (h₁.symm.trans ((D₁.pair_eq_self _).2 hc))).1.symm
        have hu2 : HalfEdge.inner u 0 ∈ D₂.ends := by
          have := (hmem h₂ (.inner u 0)).2 hu1
          rwa [Equiv.Perm.mul_apply, hfix _ (.inner u 2) (.inner w 1) (.inner u 0) (by simp)
            (by simp), hfix _ (.inner u 1) (.inner u 2) (.inner u 0) (by simp) (by simp)] at this
        have hu3 : HalfEdge.inner u 0 ∈ D₃.ends := by
          have := (hmem h₃ (.inner u 0)).2 hu2
          rwa [Equiv.Perm.mul_apply, hfix _ (.inner u 2) (.inner w 1) (.inner u 0) (by simp)
            (by simp), hfix _ (.inner u 1) (.inner u 2) (.inner u 0) (by simp) (by simp)] at this
        simp only [map_add, Finsupp.linearCombination_single, one_smul, FreeAlgebra.lift_ι_apply]
        simp only [f, if_neg (hnP hu1), if_neg (hnP hu2), if_neg (hnP hu3), add_zero]
      | @stu S T U hS =>
        obtain ⟨v, j, -⟩ := hS
        exact j.elim Fin.elim0 Fin.elim0
  intro h0
  have h1 := hφ JacobiDiagram.strut
  have hs : P JacobiDiagram.strut := by
    intro e he
    simp only [JacobiDiagram.strut, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rfl
  rw [h0, map_zero] at h1
  simp only [f, if_pos hs] at h1
  exact zero_ne_one h1

/-- `p(s ⊔ O⁰) = s`: the strut without circles is kept by the projection `B° → B`. -/
theorem legProjection_mk_strut_zero (R : Type*) [CommRing R] :
    (JacobiAlgebra.Enlarged.legProjection R Unit
        (JacobiAlgebra.Enlarged.mk R JacobiDiagram.strut 0) : JacobiAlgebra R Unit) =
      RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R Unit) (FreeAlgebra.ι R JacobiDiagram.strut) := by
  have h0 : (Polynomial.aeval (0 : JacobiAlgebra R Unit)).restrictScalars R
      (JacobiAlgebra.Enlarged.mk R JacobiDiagram.strut 0) =
      RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R Unit) (FreeAlgebra.ι R JacobiDiagram.strut) := by
    simp [JacobiAlgebra.Enlarged.mk]
  rw [JacobiAlgebra.Enlarged.legProjection, AlgHom.coe_codRestrict, AlgHom.comp_apply, h0,
    RingQuot.liftAlgHom_mkAlgHom_apply]
  change FreeAlgebra.lift R _ (FreeAlgebra.ι R JacobiDiagram.strut) = _
  rw [FreeAlgebra.lift_ι_apply, if_pos strut_isBoundaryConnected]

/-- `p(s ⊔ O⁰) ≠ 0` over a nontrivial ring. -/
theorem legProjection_mk_strut_zero_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    JacobiAlgebra.Enlarged.legProjection R Unit
      (JacobiAlgebra.Enlarged.mk R JacobiDiagram.strut 0) ≠ 0 := by
  intro h
  refine mk_strut_ne_zero R ?_
  rw [← legProjection_mk_strut_zero, h]
  rfl

/-- `s ⊔ O⁰ ≠ 0` in `B°` over a nontrivial ring. -/
theorem mk_strut_zero_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    JacobiAlgebra.Enlarged.mk R JacobiDiagram.strut 0 ≠ 0 := fun h =>
  legProjection_mk_strut_zero_ne_zero R (by rw [h, map_zero])

/-- `B°` over a nontrivial ring is not the zero ring: `s ⊔ O⁰` and `0` differ. -/
theorem enlarged_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (JacobiAlgebra.Enlarged R Unit) :=
  ⟨⟨_, _, mk_strut_zero_ne_zero R⟩⟩

/-- `p(s ⊔ O¹) = 0`: the strut beside one vertex-free circle is killed. -/
theorem legProjection_mk_strut_one (R : Type*) [CommRing R] :
    JacobiAlgebra.Enlarged.legProjection R Unit
      (JacobiAlgebra.Enlarged.mk R JacobiDiagram.strut 1) = 0 := by
  refine Subtype.ext ?_
  simp [JacobiAlgebra.Enlarged.legProjection, JacobiAlgebra.Enlarged.mk]

/-- `s ⊔ O¹ ≠ 0` in `B°` over a nontrivial ring: its coefficient at `O¹` is the class of `s`. -/
theorem mk_strut_one_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    JacobiAlgebra.Enlarged.mk R JacobiDiagram.strut 1 ≠ 0 := by
  intro h
  have h1 := congrArg (fun q => Polynomial.coeff q 1) h
  simp only [JacobiAlgebra.Enlarged.mk, Polynomial.coeff_C_mul_X_pow, if_true,
    Polynomial.coeff_zero] at h1
  exact mk_strut_ne_zero R h1

/-- `s ⊔ O⁰ ≠ s ⊔ O¹`: the number of circles is seen in `B°`. -/
theorem mk_strut_zero_ne_mk_strut_one (R : Type*) [CommRing R] [Nontrivial R] :
    JacobiAlgebra.Enlarged.mk R JacobiDiagram.strut 0 ≠
      JacobiAlgebra.Enlarged.mk R JacobiDiagram.strut 1 := fun h =>
  legProjection_mk_strut_zero_ne_zero R (by rw [h, legProjection_mk_strut_one])

/-- `p(s ⊔ O⁰ + s ⊔ O¹) = s`: on a sum, the part beside a circle drops out. -/
theorem legProjection_mk_strut_add (R : Type*) [CommRing R] :
    (JacobiAlgebra.Enlarged.legProjection R Unit
        (JacobiAlgebra.Enlarged.mk R JacobiDiagram.strut 0 +
          JacobiAlgebra.Enlarged.mk R JacobiDiagram.strut 1) : JacobiAlgebra R Unit) =
      RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R Unit) (FreeAlgebra.ι R JacobiDiagram.strut) := by
  rw [map_add, legProjection_mk_strut_one, add_zero, legProjection_mk_strut_zero]

/-- `p : B° → B` is not injective over a nontrivial ring: it kills `s ⊔ O¹ ≠ 0`. -/
theorem legProjection_not_injective (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Function.Injective (JacobiAlgebra.Enlarged.legProjection R Unit) := fun h =>
  mk_strut_one_ne_zero R (h (by rw [legProjection_mk_strut_one, map_zero]))

end WheelingEnlargedExample
