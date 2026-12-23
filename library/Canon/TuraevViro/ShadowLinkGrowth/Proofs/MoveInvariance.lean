/-
The sum over colourings of a marked gluing is kept by the four moves.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.PatchSum

/-!
# Invariance under the four moves with marked vertices

For the weights of a move system the sum over the colourings of a marked gluing, with a factor for
each vertex without a marked corner, is the same for gluings joined by relabellings, 2–3 moves and
1–4 moves at vertices that are not marked.

## Main results

* `TetrahedralGluing.MarkedGluing.colouringSum_twoThree`
* `TetrahedralGluing.MarkedGluing.colouringSum_oneFour`
* `TetrahedralGluing.MarkedEquivalent.colouringSum_eq`
-/

noncomputable section

open Equiv Function Finset

namespace TetrahedralGluing

namespace Patch

/-- The names at the ports of the bipyramid. -/
def bipyramidPortNames (b : Fin 2 × Fin 3) : Fin 4 ↪ Fin 5 :=
  ⟨fun a => twoVertex ((twoBipyramid.portFace b).1, twoBipyramid.map (.inr b) a), by
    revert b
    decide +kernel⟩

/-- The names at the ports of a tetrahedron. -/
def tetrahedronPortNames (b : Fin 4) : Fin 4 ↪ Fin 5 :=
  ⟨fun a => oneVertex (0, tetrahedron.map (.inr b) a), by
    revert b
    decide +kernel⟩

/-- Two tetrahedra share their common names around a face that joins them, when the other lacks
the name of the corner opposite to it. -/
theorem joined_of_partner {α B V : Type} {P : Patch α B} {name : α × Fin 4 → V}
    (h : ∀ i j, i = j ∨ ∃ c, (∀ a, name (j, a) ≠ name (i, c)) ∧
      Sum.map Prod.fst id (P.partner (.inl (i, c))) = .inl j) (i j : α) (a b a' b' : Fin 4)
    (he : s(name (i, a), name (i, b)) = s(name (j, a'), name (j, b'))) :
    i = j ∨ ∃ c, c ≠ a ∧ c ≠ b ∧ Sum.map Prod.fst id (P.partner (.inl (i, c))) = .inl j := by
  refine (h i j).imp_right fun ⟨c, hc, hp⟩ => ⟨c, ?_, ?_, hp⟩ <;> rintro rfl
  · exact (Sym2.mem_iff.1 (he ▸ Sym2.mem_mk_left _ _)).elim (hc _ ·.symm) (hc _ ·.symm)
  · exact (Sym2.mem_iff.1 (he ▸ Sym2.mem_mk_right _ _)).elim (hc _ ·.symm) (hc _ ·.symm)

/-- The names of the two tetrahedra of a bipyramid. -/
def twoNames : twoBipyramid.Names bipyramidPortNames where
  name := twoVertex
  injective := by decide +kernel
  inner := by decide +kernel
  port := by decide +kernel
  joined := joined_of_partner (by decide +kernel)

/-- The names of the three tetrahedra of a bipyramid. -/
def threeNames : threeBipyramid.Names bipyramidPortNames where
  name := threeVertex
  injective := by decide +kernel
  inner := by decide +kernel
  port := by decide +kernel
  joined := joined_of_partner (by decide +kernel)

/-- The names of a tetrahedron. -/
def oneNames : tetrahedron.Names tetrahedronPortNames where
  name := oneVertex
  injective := by decide +kernel
  inner := by decide +kernel
  port := by decide +kernel
  joined := fun i j a b a' b' _ => .inl (Subsingleton.elim i j)

/-- The names of the cones over the faces of a tetrahedron. -/
def fourNames : coneTetrahedra.Names tetrahedronPortNames where
  name := fourVertex
  injective := by decide +kernel
  inner := by decide +kernel
  port := by decide +kernel
  joined := joined_of_partner (by decide +kernel)

/-- Every pair of names occurs in the three tetrahedra. -/
theorem isEmpty_absent_threeNames : IsEmpty threeNames.Absent := by
  refine ⟨fun z => ?_⟩
  obtain ⟨z, hz⟩ := z
  induction z with
  | h u v =>
    have key : ∀ u v : Fin 5, ∃ (i : Fin 3) (a b : Fin 4),
        threeVertex (i, a) = u ∧ threeVertex (i, b) = v := by decide +kernel
    obtain ⟨i, a, b, rfl, rfl⟩ := key u v
    exact hz i s(a, b) rfl

/-- Every pair of names occurs in the cones. -/
theorem isEmpty_absent_fourNames : IsEmpty fourNames.Absent := by
  refine ⟨fun z => ?_⟩
  obtain ⟨z, hz⟩ := z
  induction z with
  | h u v =>
    have key : ∀ u v : Fin 5, ∃ (i : Fin 4) (a b : Fin 4),
        fourVertex (i, a) = u ∧ fourVertex (i, b) = v := by decide +kernel
    obtain ⟨i, a, b, rfl, rfl⟩ := key u v
    exact hz i s(a, b) rfl

/-- The two tetrahedra lack the axis alone. -/
theorem absent_twoNames (z : twoNames.Absent) : z.1 = s(3, 4) := by
  obtain ⟨z, hz⟩ := z
  induction z with
  | h u v =>
    have key : ∀ u v : Fin 5, (∃ (i : Fin 2) (a b : Fin 4),
        twoVertex (i, a) = u ∧ twoVertex (i, b) = v) ∨ s(u, v) = s(3, 4) := by decide +kernel
    rcases key u v with ⟨i, a, b, rfl, rfl⟩ | h
    · exact absurd rfl (hz i s(a, b))
    · exact h

/-- The axis is absent from the two tetrahedra. -/
def axisPair : {z : twoNames.Absent // ¬z.1.IsDiag} :=
  ⟨⟨s(3, 4), fun i y => by
    induction y with
    | h a b => revert i a b; decide +kernel⟩, by decide⟩

/-- The tetrahedron lacks the centre and its edges to the vertices. -/
theorem absent_oneNames (z : oneNames.Absent) : ∃ u : Fin 5, z.1 = s(u, 4) := by
  obtain ⟨z, hz⟩ := z
  induction z with
  | h u v =>
    have key : ∀ u v : Fin 5, (∃ a b : Fin 4, oneVertex (0, a) = u ∧ oneVertex (0, b) = v) ∨
        ∃ x : Fin 5, s(u, v) = s(x, 4) := by decide +kernel
    rcases key u v with ⟨a, b, rfl, rfl⟩ | h
    · exact absurd rfl (hz 0 s(a, b))
    · exact h

/-- The pair of a name and the centre is absent from the tetrahedron. -/
def centrePair (u : Fin 5) : oneNames.Absent :=
  ⟨s(u, 4), fun i y => by
    induction y with
    | h a b => revert u i a b; decide +kernel⟩

/-- The absent edges of the tetrahedron are those from its vertices to the centre. -/
def centreEdges : Fin 4 ≃ {z : oneNames.Absent // ¬z.1.IsDiag} :=
  Equiv.ofBijective (fun u => ⟨centrePair u.castSucc, by
    simpa [centrePair] using (Fin.castSucc_lt_last u).ne⟩) ⟨fun u v h => by
      have h' : s(u.castSucc, (4 : Fin 5)) = s(v.castSucc, 4) := congrArg (fun z => z.1.1) h
      rcases Sym2.eq_iff.1 h' with ⟨h', -⟩ | ⟨h', -⟩
      · exact Fin.castSucc_injective _ h'
      · exact absurd h' (Fin.castSucc_lt_last u).ne, fun z => by
    obtain ⟨u, hu⟩ := absent_oneNames z.1
    induction u using Fin.lastCases with
    | last => exact absurd (by rw [hu]; rfl) z.2
    | cast u => exact ⟨u, Subtype.ext (Subtype.ext hu.symm)⟩⟩

end Patch

namespace MarkedGluing

open Patch

variable {ι R : Type} [CommRing R] [Fintype ι] [Nonempty ι] {w : ι → R} {h : ι → ι → ι → R}
  {t : ι → ι → ι → ι → ι → ι → R} {κ η : R}

/-- **A 2–3 move keeps the sum.** -/
theorem colouringSum_twoThree (H : Canon.RobertsDouble.IsMoveSystem w h t κ) (hη : η * κ = 1)
    {τ : Type} [Finite τ] (C : Context τ (Fin 2 × Fin 3)) (m : τ × Fin 4 → Prop)
    (μ : Fin 5 → Prop) :
    colouringSum w h t η (twoBipyramid.withMarks C m (μ ∘ twoVertex)) =
      colouringSum w h t η (threeBipyramid.withMarks C m (μ ∘ threeVertex)) := by
  classical
  have : Unique {z : twoNames.Absent // ¬z.1.IsDiag} :=
    { default := axisPair
      uniq := fun z => Subtype.ext (Subtype.ext (absent_twoNames z.1)) }
  have hdiag : IsEmpty {z : twoNames.Absent // z.1.IsDiag} :=
    ⟨fun z => by have := z.2; rw [absent_twoNames z.1] at this; exact absurd this (by decide)⟩
  refine (Names.colouringSum_replace (N := twoNames) H C threeNames isEmpty_absent_threeNames
    {(0, 3)} (by decide +kernel) (by decide +kernel) {(0, 1), (0, 2), (1, 2)} (by decide +kernel)
    (by decide +kernel) (fun e => ?_) hη m μ ?_).symm
  · rw [Nat.card_eq_zero.2 (.inl hdiag), pow_zero, one_mul,
      ← finsum_comp_equiv (Equiv.funUnique {z : twoNames.Absent // ¬z.1.IsDiag} ι).symm,
      finsum_eq_sum_of_fintype]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) ((H.pentagon (e s(0, 1)) (e s(0, 2)) (e s(0, 3))
      (e s(0, 4)) (e s(1, 2)) (e s(1, 3)) (e s(1, 4)) (e s(2, 3)) (e s(2, 4))).trans ?_)
    · set xe : Sym2 (Fin 5) → ι :=
        Function.extend (fun z : {z : twoNames.Absent // ¬z.1.IsDiag} => z.1.1)
          ((Equiv.funUnique _ ι).symm x) e
      have hinj : Injective fun z : {z : twoNames.Absent // ¬z.1.IsDiag} => z.1.1 :=
        fun a b e => Subsingleton.elim a b
      have h34 : xe s(3, 4) = x :=
        (hinj.extend_apply _ _ axisPair).trans (by simp [uniqueElim])
      have hold : ∀ p : Sym2 (Fin 5), p ≠ s(3, 4) → xe p = e p := fun p hp =>
        extend_apply' _ _ _ fun ⟨z, hz⟩ => hp (hz.symm.trans (absent_twoNames z.1))
      simp only [finprod_unique, Equiv.funUnique_symm_apply, uniqueElim_default, Names.patchWeight,
        threeNames, threeVertex, tetTerm, faceTerm, Fin.prod_univ_three, Fin.isValue,
        Finset.prod_insert, Finset.prod_singleton, mem_insert, mem_singleton, Prod.mk.injEq,
        Fin.reduceEq, and_false, and_true, or_false, not_false_eq_true, Fin.succAbove,
        Fin.reduceCastSucc, Fin.reduceSucc, Fin.reduceLT, if_true, if_false]
      simp only [Sym2.eq_swap (a := (4 : Fin 5)), h34, hold s(0, 1) (by decide),
        hold s(0, 2) (by decide), hold s(0, 3) (by decide), hold s(0, 4) (by decide),
        hold s(1, 2) (by decide), hold s(1, 3) (by decide), hold s(1, 4) (by decide),
        hold s(2, 3) (by decide), hold s(2, 4) (by decide)]
      rw [H.t_swap23 (e s(0, 1)) (e s(0, 4)), H.t_swap12 (e s(0, 4)) (e s(0, 2)),
        H.t_swap23 (e s(0, 2)) (e s(0, 4)), H.t_swap01 (e s(1, 4)) (e s(2, 4)),
        H.t_swap12 (e s(1, 4)) (e s(1, 2)), H.t_swap23 (e s(1, 2)) (e s(1, 4)),
        ← H.h_rotate (e s(2, 3)) (e s(2, 4)) x, ← H.h_rotate (e s(1, 3)) (e s(1, 4)) x,
        H.h_swap (e s(0, 4)) (e s(0, 3))]
      ring
    · simp only [Names.patchWeight, twoNames, twoVertex, tetTerm, faceTerm, Fin.prod_univ_two,
        Fin.isValue, Finset.prod_singleton, Fin.reduceEq, Fin.succAbove, Fin.reduceCastSucc,
        Fin.reduceSucc, Fin.reduceLT, if_true, if_false]
  · intro u hu
    exfalso
    revert u
    decide +kernel

/-- **A 1–4 move at a vertex that is not marked keeps the sum.** -/
theorem colouringSum_oneFour (H : Canon.RobertsDouble.IsMoveSystem w h t κ) (hη : η * κ = 1)
    {τ : Type} [Finite τ] (C : Context τ (Fin 4)) (m : τ × Fin 4 → Prop)
    (μ : Fin 5 → Prop) (hμ : ¬μ 4) :
    colouringSum w h t η (tetrahedron.withMarks C m (μ ∘ oneVertex)) =
      colouringSum w h t η (coneTetrahedra.withMarks C m (μ ∘ fourVertex)) := by
  classical
  have : Fintype {z : oneNames.Absent // ¬z.1.IsDiag} := Fintype.ofEquiv _ centreEdges
  have hcard : Nat.card {z : oneNames.Absent // z.1.IsDiag} = 1 := by
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨centrePair 4, rfl⟩, fun z => ?_⟩
    obtain ⟨u, hu⟩ := absent_oneNames z.1
    have hd := z.2
    rw [hu] at hd
    exact Subtype.ext (Subtype.ext (hu.trans (by rw [Sym2.mk_isDiag_iff.1 hd]; rfl)))
  refine (Names.colouringSum_replace (N := oneNames) H C fourNames isEmpty_absent_fourNames
    ∅ (by decide +kernel) (by simp) {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
    (by decide +kernel) (by decide +kernel) (fun e => ?_) hη m μ fun u hu => ?_).symm
  · let E : ι × ι × ι × ι ≃ (Fin 4 → ι) :=
      { toFun := fun z => ![z.1, z.2.1, z.2.2.1, z.2.2.2]
        invFun := fun x => (x 0, x 1, x 2, x 3)
        left_inv := fun z => by simp
        right_inv := fun x => by funext i; fin_cases i <;> rfl }
    rw [hcard, pow_one, ← finsum_comp_equiv (E.trans (centreEdges.arrowCongr (Equiv.refl ι))),
      finsum_eq_sum_of_fintype]
    simp only [Fintype.sum_prod_type]
    refine Eq.trans (sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      sum_congr rfl fun d _ => ?_) ((H.tetrahedronVertex (e s(0, 1)) (e s(0, 2)) (e s(0, 3))
        (e s(1, 2)) (e s(1, 3)) (e s(2, 3))).trans ?_)
    · set x := (E.trans (centreEdges.arrowCongr (Equiv.refl ι))) (a, b, c, d) with hx
      set xe : Sym2 (Fin 5) → ι :=
        Function.extend (fun z : {z : oneNames.Absent // ¬z.1.IsDiag} => z.1.1) x e
      have hinj : Injective fun z : {z : oneNames.Absent // ¬z.1.IsDiag} => z.1.1 :=
        fun a b e => Subtype.ext (Subtype.ext e)
      have hu : ∀ u : Fin 4, xe s(u.castSucc, 4) = ![a, b, c, d] u := fun u =>
        (hinj.extend_apply _ _ (centreEdges u)).trans (by simp [hx, E])
      have hold : ∀ p : Sym2 (Fin 5), (∀ v, p ≠ s(v, 4)) → xe p = e p := fun p hp =>
        extend_apply' _ _ _ fun ⟨z, hz⟩ => by
          obtain ⟨v, hv⟩ := absent_oneNames z.1
          exact hp v (hz.symm.trans hv)
      have hw : (∏ᶠ z, w (x z)) = w a * w b * w c * w d := by
        rw [finprod_eq_prod_of_fintype, ← Equiv.prod_comp centreEdges, Fin.prod_univ_four]
        simp [hx, E]
      have hu0 := hu 0
      have hu1 := hu 1
      have hu2 := hu 2
      have hu3 := hu 3
      simp only [Fin.isValue, Fin.reduceCastSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hu0 hu1 hu2 hu3
      simp only [hw, Names.patchWeight, fourNames, fourVertex, tetTerm, faceTerm,
        Fin.prod_univ_four, Fin.isValue, Finset.prod_insert, Finset.prod_singleton, mem_insert,
        mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false, and_true, or_false,
        not_false_eq_true, Fin.succAbove, Fin.reduceCastSucc, Fin.reduceSucc, Fin.reduceLT,
        if_true, if_false]
      simp only [Sym2.eq_swap (a := (4 : Fin 5)), hu0, hu1, hu2, hu3,
        hold s(0, 1) (by decide), hold s(0, 2) (by decide), hold s(0, 3) (by decide),
        hold s(1, 2) (by decide), hold s(1, 3) (by decide), hold s(2, 3) (by decide)]
      rw [H.t_swap01 b c, H.t_swap12 b (e s(1, 2)), H.t_swap23 (e s(1, 2)) b,
        H.t_swap12 a (e s(0, 2)), H.t_swap23 (e s(0, 2)) a, H.t_swap23 (e s(0, 1)) a,
        ← H.h_rotate (e s(2, 3)) c d, ← H.h_rotate (e s(1, 3)) b d, ← H.h_rotate (e s(1, 2)) b c,
        H.h_swap a (e s(0, 3)), H.h_swap a (e s(0, 2))]
      ring
    · simp only [Names.patchWeight, oneNames, oneVertex, tetTerm, Fin.prod_univ_one,
        Finset.prod_empty, mul_one, Fin.isValue, Fin.reduceCastSucc]
  · induction u using Fin.lastCases with
    | last => exact hμ
    | cast u => exact absurd rfl (hu 0 u)

end MarkedGluing

namespace MarkedEquivalent

variable {ι R : Type} [CommRing R] [Fintype ι] [Nonempty ι] {w : ι → R} {h : ι → ι → ι → R}
  {t : ι → ι → ι → ι → ι → ι → R} {κ η : R} {X Y : MarkedGluing}

omit [CommRing R] [Fintype ι] [Nonempty ι] in
/-- A sum with a finite type is finite as soon as a sum of its left summand with one is. -/
private theorem finite_sum_of_finite_sum {α β γ : Type} [Finite γ] (h : Finite (α ⊕ β)) :
    Finite (α ⊕ γ) :=
  have : Finite α := Finite.of_injective (Sum.inl : α → α ⊕ β) Sum.inl_injective
  inferInstance

omit [CommRing R] [Fintype ι] [Nonempty ι] in
/-- Gluings joined by the four moves have finitely many tetrahedra together. -/
theorem finite_iff (hXY : MarkedEquivalent X Y) : Finite X.index ↔ Finite Y.index := by
  induction hXY with
  | rel X Y hstep =>
    cases hstep with
    | relabel K m e π m' _ => exact e.finite_iff
    | twoThree C m μ => exact ⟨finite_sum_of_finite_sum, finite_sum_of_finite_sum⟩
    | oneFour C m μ _ => exact ⟨finite_sum_of_finite_sum, finite_sum_of_finite_sum⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Marked gluings joined by the four moves have one sum over colourings.** -/
theorem colouringSum_eq (H : Canon.RobertsDouble.IsMoveSystem w h t κ) (hη : η * κ = 1)
    [Finite X.index] (hXY : MarkedEquivalent X Y) :
    X.colouringSum w h t η = Y.colouringSum w h t η := by
  rename_i hX
  revert hX
  induction hXY with
  | rel X Y hstep =>
    intro hX
    cases hstep with
    | relabel K m e π m' hm =>
      exact (MarkedGluing.colouringSum_relabel H K m e π m' hm η).symm
    | twoThree C m μ =>
      rename_i τ
      have : Finite τ := @Finite.sum_left τ (Fin 2) hX
      exact MarkedGluing.colouringSum_twoThree H hη C m μ
    | oneFour C m μ hμ =>
      rename_i τ _
      have : Finite τ := @Finite.sum_left τ (Fin 1) hX
      exact MarkedGluing.colouringSum_oneFour H hη C m μ hμ
  | refl => intro _; rfl
  | symm X Y hXY ih =>
    intro hY
    exact (@ih ((finite_iff hXY).2 hY)).symm
  | trans X Y Z hXY _ ih ih' =>
    intro hX
    exact (@ih hX).trans (@ih' ((finite_iff hXY).1 hX))

end MarkedEquivalent

end TetrahedralGluing

end
