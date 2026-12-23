import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space

noncomputable section

namespace JacobiAlgebra

open JacobiDiagram

variable (R : Type*) [CommRing R] (L : Type*)

/-- The class map `A_f(∅ ∪ L) → A_f(∅ ∪ L)` from the space of diagrams modulo renaming, AS, IHX
and STU to the algebra whose product is disjoint union: the class of `D` goes to the class of `D`.
See more: Bar-Natan–Le–Thurston, Two applications of elementary knot theory to Lie algebras
and Vassiliev invariants, §2.2, unnumbered.
Catalogue: qt-def-product-on-the-space-of-jacobi-diagrams-disjoint-union-produ. -/
def ofJacobiSpace : JacobiSpace R (.twist 0) L →ₗ[R] JacobiAlgebra R L :=
  Submodule.liftQ _
    (Finsupp.linearCombination R fun D => RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D))
    (by
      rw [Submodule.span_le]
      intro r hr
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have h := RingQuot.mkAlgHom_rel R (AlgRel.relator (R := R) (L := L) hr)
      rw [map_zero] at h
      have h2 := Finsupp.apply_linearCombination
        (f := (RingQuot.mkAlgHom R (AlgRel R L)).toLinearMap) (v := FreeAlgebra.ι R) (l := r)
      rw [AlgHom.toLinearMap_apply, h] at h2
      exact h2.symm)

/-- The class map sends the class of a diagram to the class of that diagram.
See more: Bar-Natan–Le–Thurston, Two applications of elementary knot theory to Lie algebras
and Vassiliev invariants, §2.2, unnumbered.
Catalogue: qt-def-product-on-the-space-of-jacobi-diagrams-disjoint-union-produ. -/
theorem ofJacobiSpace_mk (D : JacobiDiagram (.twist 0) L) :
    ofJacobiSpace R L (Submodule.Quotient.mk (Finsupp.single D 1)) =
      RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D) := by
  rw [ofJacobiSpace, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

open Classical in
/-- In `A_f(∅ ∪ L)` the product of the classes of two diagrams is the class of one diagram: the
disjoint union of the first, renamed apart, with the second.
See more: Bar-Natan–Le–Thurston, Two applications of elementary knot theory to Lie algebras
and Vassiliev invariants, §2.2, unnumbered.
Catalogue: qt-def-product-on-the-space-of-jacobi-diagrams-disjoint-union-produ. -/
theorem exists_mk_mul_mk (D E : JacobiDiagram (.twist 0) L) :
    ∃ F : JacobiDiagram (.twist 0) L,
      RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D) *
          RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R E) =
        RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R F) := by
  have hnofoot : ∀ j : Fin (TangleSkeleton.twist 0).circles ⊕ Fin (TangleSkeleton.twist 0).arcs,
      False := fun j => j.elim (fun i => i.elim0) (fun i => i.elim0)
  let idx : HalfEdge (.twist 0) L → ℕ
    | .inner v _ => v
    | .leg _ n => n
    | .foot _ t => t
  obtain ⟨τ, hτ, hτN⟩ : ∃ τ : ℕ → ℕ, (∀ v, τ (τ v) = v) ∧
      ∀ v, v < (D.ends ∪ E.ends).sup idx + 1 → (D.ends ∪ E.ends).sup idx + 1 ≤ τ v := by
    refine ⟨fun v => if v < (D.ends ∪ E.ends).sup idx + 1 then
      v + ((D.ends ∪ E.ends).sup idx + 1) else
      if v < 2 * ((D.ends ∪ E.ends).sup idx + 1) then v - ((D.ends ∪ E.ends).sup idx + 1)
      else v, fun v => ?_, fun v hv => ?_⟩
    · dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs; omega
  have hidx : ∀ e ∈ D.ends ∪ E.ends, idx e < (D.ends ∪ E.ends).sup idx + 1 :=
    fun e he => Nat.lt_succ_of_le (Finset.le_sup he)
  let s : HalfEdge (.twist 0) L → HalfEdge (.twist 0) L
    | .inner v k => .inner (τ v) k
    | .leg y n => .leg y (τ n)
    | .foot j t => .foot j t
  have hs : Function.Involutive s := by
    rintro (⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩) <;> simp only [s, hτ]
  let σ := Function.Involutive.toPerm s hs
  have hσσ : ∀ e, σ (σ e) = e := hs
  let D' : JacobiDiagram (.twist 0) L :=
    { ends := D.ends.map σ.toEmbedding
      pair := fun e => σ (D.pair (σ e))
      pair_pair := fun e => by simp only [hσσ, D.pair_pair]
      pair_eq_self := fun e => by
        rw [Finset.mem_map_equiv, ← D.pair_eq_self]
        change _ ↔ D.pair (σ e) = σ e
        exact ⟨fun h => by have := congrArg σ h; rwa [hσσ] at this, fun h => by
          rw [h, hσσ]⟩
      inner_mem := fun v k k' h => by
        rw [Finset.mem_map_equiv] at h ⊢
        exact D.inner_mem (τ v) k k' h }
  have hiso : IsIso D D' := ⟨σ, fun e => by
      change σ (D.pair (σ (σ e))) = σ (D.pair e); rw [hσσ],
    fun v => ⟨τ v, 0, fun k => by rw [add_zero]; rfl⟩, fun y n => ⟨τ n, rfl⟩,
    fun _ t => t, fun _ _ => rfl, fun _ _ _ _ _ h => h,
    fun _ _ _ _ _ _ _ h1 h2 => Or.inl ⟨h1, h2⟩⟩
  have hdisj : Disjoint D'.ends E.ends := by
    rw [Finset.disjoint_left]
    intro a ha haE
    have ha' : σ a ∈ D.ends := (Finset.mem_map_equiv).1 ha
    have h1 := hidx _ (Finset.mem_union_left _ ha')
    have h2 := hidx _ (Finset.mem_union_right _ haE)
    rcases a with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · have := hτN v h2; change τ v < _ at h1; omega
    · have := hτN n h2; change τ n < _ at h1; omega
    · exact hnofoot j
  have hD'p : ∀ e ∈ D'.ends, D'.pair e ∈ D'.ends := fun e he => by
    by_contra hn
    exact (D'.pair_eq_self e).1 (by rw [← (D'.pair_eq_self _).2 hn, D'.pair_pair]) he
  have hEp : ∀ e ∈ E.ends, E.pair e ∈ E.ends := fun e he => by
    by_contra hn
    exact (E.pair_eq_self e).1 (by rw [← (E.pair_eq_self _).2 hn, E.pair_pair]) he
  let F : JacobiDiagram (.twist 0) L :=
    { ends := D'.ends ∪ E.ends
      pair := fun e => if e ∈ D'.ends then D'.pair e else E.pair e
      pair_pair := fun e => by
        by_cases he : e ∈ D'.ends
        · simp only [he, if_true, hD'p e he, D'.pair_pair]
        · by_cases hE : e ∈ E.ends
          · have : E.pair e ∉ D'.ends := Finset.disjoint_right.1 hdisj (hEp e hE)
            simp only [he, if_false, this, E.pair_pair]
          · have h' := (E.pair_eq_self e).2 hE
            simp only [he, if_false, h']
      pair_eq_self := fun e => by
        by_cases he : e ∈ D'.ends
        · simp only [he, if_true, Finset.mem_union, true_or, not_true_eq_false,
            iff_false]
          exact fun h => (D'.pair_eq_self e).1 h he
        · simp only [he, if_false, Finset.mem_union, false_or, E.pair_eq_self]
      inner_mem := fun v k k' h => by
        rw [Finset.mem_union] at h ⊢
        exact h.imp (D'.inner_mem v k k') (E.inner_mem v k k') }
  have hu1 : IsDisjUnion D' E F := ⟨hdisj, fun e => Finset.mem_union,
    fun e he => if_pos he, fun e he => if_neg (Finset.disjoint_right.1 hdisj he)⟩
  have hDD' : RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D) =
      RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D') := by
    have := RingQuot.mkAlgHom_rel R (AlgRel.relator (R := R) (L := L) (Relator.iso hiso))
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, map_zero] at this
    exact sub_eq_zero.1 this
  have h1 := RingQuot.mkAlgHom_rel R (AlgRel.union (R := R) hu1)
  rw [map_mul] at h1
  exact ⟨F, by rw [hDD', h1]⟩

/-- The class map `A_f(∅ ∪ L) → A_f(∅ ∪ L)` from the space to the algebra is onto: the algebra
is spanned by the classes of single diagrams, products of diagrams being disjoint unions and the
unit the empty diagram.
See more: Bar-Natan–Le–Thurston, Two applications of elementary knot theory to Lie algebras
and Vassiliev invariants, §2.2, unnumbered.
Catalogue: qt-def-product-on-the-space-of-jacobi-diagrams-disjoint-union-produ. -/
theorem ofJacobiSpace_surjective : Function.Surjective (ofJacobiSpace R L) := by
  let S := LinearMap.range (ofJacobiSpace R L)
  have hmk : ∀ D : JacobiDiagram (.twist 0) L,
      RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D) ∈ S := fun D =>
    ⟨_, ofJacobiSpace_mk R L D⟩
  have hgen : ∀ (D : JacobiDiagram (.twist 0) L) (y), y ∈ S →
      RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D) * y ∈ S := by
    rintro D _ ⟨q, rfl⟩
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    induction p using Finsupp.induction_linear with
    | zero => rw [Submodule.Quotient.mk_zero, map_zero, mul_zero]; exact S.zero_mem
    | add p p' hp hp' =>
      rw [Submodule.Quotient.mk_add, map_add, mul_add]; exact S.add_mem hp hp'
    | single E r =>
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul, map_smul, ofJacobiSpace_mk,
        mul_smul_comm]
      obtain ⟨F, hF⟩ := exists_mk_mul_mk R L D E
      rw [hF]
      exact S.smul_mem r (hmk F)
  have hall : ∀ (a : FreeAlgebra R (JacobiDiagram (.twist 0) L)) (y), y ∈ S →
      RingQuot.mkAlgHom R (AlgRel R L) a * y ∈ S := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      intro y hy
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact S.smul_mem r hy
    | grade1 D => exact hgen D
    | mul a b ha hb => intro y hy; rw [map_mul, mul_assoc]; exact ha _ (hb y hy)
    | add a b ha hb => intro y hy; rw [map_add, add_mul]; exact S.add_mem (ha y hy) (hb y hy)
  let e : JacobiDiagram (.twist 0) L :=
    { ends := ∅
      pair := id
      pair_pair := fun _ => rfl
      pair_eq_self := fun _ => by simp
      inner_mem := fun _ _ _ h => by simp at h }
  have hone : (1 : JacobiAlgebra R L) ∈ S := by
    have h := RingQuot.mkAlgHom_rel R (AlgRel.empty (R := R) (D := e) rfl)
    rw [map_one] at h
    rw [← h]
    exact hmk e
  intro x
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (AlgRel R L) x
  have := hall a 1 hone
  rw [mul_one] at this
  exact this

end JacobiAlgebra
