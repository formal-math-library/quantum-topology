/-
Tests for the SL₂ representation ring of a group.
-/
import Canon.Lemmas.Checks.CharacterVariety.UniversalRings
import Canon.Published2.SL2RepRing

/-!
# Tests for the representation ring

A family of matrices satisfies the relations exactly when it is a representation in `SL₂`, and the
relations generate the ideal by which the representation ring is defined.  Representations in
`SL₂(B)` correspond to maps to `B`, and under this correspondence the action of a matrix is
conjugation of representations and the map of an isomorphism of groups is restriction along it.
-/

namespace Published2.SL2RepRing.Sanity

open CharacterVariety Matrix MvPolynomial
open scoped MatrixGroups

variable {k : Type*} [CommRing k] {G G' : Type*} [Group G] [Group G'] {B : Type*} [CommRing B]
  [Algebra k B]

/-- A family of matrices satisfies the relations exactly when it is a representation in `SL₂`. -/
theorem forall_relations_iff (M : G → Matrix (Fin 2) (Fin 2) k) :
    (∀ p ∈ relations k G, eval (fun x => M x.1 x.2.1 x.2.2) p = 0) ↔
      ∃ ρ : G →* SL(2, k), ∀ g, (ρ g).1 = M g := by
  let E := eval (R := k) fun x : G × Fin 2 × Fin 2 => M x.1 x.2.1 x.2.2
  have hX : ∀ g i j, E (genericMatrix k G g i j) = M g i j := fun g i j => eval_X _
  have h1 : ∀ i j, E ((genericMatrix k G 1 - 1) i j) = (M 1 - 1) i j := fun i j => by
    rw [Matrix.sub_apply, map_sub, hX, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hm : ∀ g h i j, E ((genericMatrix k G (g * h) -
      genericMatrix k G g * genericMatrix k G h) i j) = (M (g * h) - M g * M h) i j :=
    fun g h i j => by simp [hX, Matrix.mul_apply]
  have hd : ∀ g, E ((genericMatrix k G g).det - 1) = (M g).det - 1 := fun g => by
    simp [hX, Matrix.det_fin_two]
  constructor
  · intro h
    refine ⟨⟨⟨fun g => ⟨M g, sub_eq_zero.1 ((hd g).symm.trans (h _ (.inr ⟨g, rfl⟩)))⟩, ?_⟩, ?_⟩,
      fun g => rfl⟩
    · exact Subtype.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
        (h1 i j).symm.trans (h _ (.inl (.inl ⟨i, j, rfl⟩)))))
    · exact fun g h' => Subtype.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
        (hm g h' i j).symm.trans (h _ (.inl (.inr ⟨g, h', i, j, rfl⟩)))))
  · rintro ⟨ρ, hρ⟩ p ((⟨i, j, rfl⟩ | ⟨g, h, i, j, rfl⟩) | ⟨g, rfl⟩)
    · rw [h1, ← hρ, map_one]
      simp
    · rw [hm, ← hρ, ← hρ, ← hρ, map_mul]
      simp
    · rw [hd, ← hρ, (ρ g).2, sub_self]

/-- The relations generate the ideal by which the representation ring is defined. -/
theorem span_relations : Ideal.span (relations k G) = Ideal.span (repRelations k G) := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ((⟨i, j, rfl⟩ | ⟨g, h, i, j, rfl⟩) | ⟨g, rfl⟩)
    · refine Ideal.Quotient.eq_zero_iff_mem.1 (?_ : RepRing.mk k G _ = 0)
      have h : RepRing.mk k G (genericMatrix k G 1 i j) = _ :=
        congrFun (congrFun (RepRing.univMatrix_one k G) i) j
      rw [Matrix.sub_apply, map_sub, h, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    · rw [← neg_sub]
      exact neg_mem (Ideal.subset_span (.inl ⟨g, h, i, j, rfl⟩))
    · exact Ideal.subset_span (.inr ⟨g, rfl⟩)
  · rintro _ (⟨g, h, i, j, rfl⟩ | ⟨g, rfl⟩)
    · rw [← neg_sub]
      exact neg_mem (Ideal.subset_span (.inl (.inr ⟨g, h, i, j, rfl⟩)))
    · exact Ideal.subset_span (.inr ⟨g, rfl⟩)

/-- The value of the classifying map at an indeterminate. -/
theorem classifyingMap_mk_X (ρ : G →* SL(2, B)) (g : G) (i j : Fin 2) :
    classifyingMap k ρ (RepRing.mk k G (X (g, i, j))) = (ρ g).1 i j :=
  congrFun (congrFun (RepRing.map_liftHom_univMatrix (k := k) ρ g) i) j

/-- The representations of `G` in `SL₂(B)` are the maps from the representation ring to `B`. -/
theorem bijective_classifyingMap :
    Function.Bijective (classifyingMap k : (G →* SL(2, B)) → RepRing k G →ₐ[k] B) :=
  RepRing.lift.bijective

/-- A matrix acts on the functions of representations through the conjugation of representations by
its inverse. -/
theorem classifyingMap_comp_conjAction (ρ ρ' : G →* SL(2, k)) (A : GL (Fin 2) k)
    (h : ∀ g, (ρ' g).1 = A⁻¹.1 * (ρ g).1 * A.1) :
    (classifyingMap k ρ).comp (conjAction k G A) = classifyingMap k ρ' := by
  refine RepRing.algHom_ext_univMatrix k G fun g =>
    (RepRing.map_comp_conjHom_univMatrix _ _ g).trans ?_
  rw [classifyingMap, classifyingMap, RepRing.map_liftHom_univMatrix,
    RepRing.map_liftHom_univMatrix, h]
  simp

/-- Proportional matrices act alike. -/
theorem conjAction_eq_of_smul (A A' : GL (Fin 2) k) (c : k) (h : A.1 = c • A'.1) :
    conjAction k G A = conjAction k G A' :=
  RepRing.conjHom_eq_of_smul k G A A' c h

/-- The representation ring of `SLₙ` for `n = 2` is isomorphic to the one for `SL₂`, and the
isomorphism respects the conjugation by a matrix. -/
theorem repRingEquiv_conjAction (A : GL (Fin 2) k) (x : RepRing k G) :
    Checks.UniversalRings.repRingEquiv k G (conjAction k G A x) =
      Skein.conjAction k 2 G A (Checks.UniversalRings.repRingEquiv k G x) :=
  Checks.UniversalRings.repRingEquiv_conjHom k G _ x

/-- The isomorphism of representation rings makes of a function of the representations of `G` one of
the representations of `G'`, by restriction along the isomorphism of groups. -/
theorem classifyingMap_comp_congr (e : G ≃* G') (ρ : G' →* SL(2, B)) :
    (classifyingMap k ρ).comp (congr k e).toAlgHom = classifyingMap k (ρ.comp e.toMonoidHom) := by
  refine RepRing.algHom_ext_univMatrix k G fun g => ?_
  rw [AlgHom.coe_comp, ← Matrix.map_map]
  refine (congrArg (Matrix.map · _) (map_mapHom k e.toMonoidHom g)).trans ?_
  rw [classifyingMap, classifyingMap, RepRing.map_liftHom_univMatrix,
    RepRing.map_liftHom_univMatrix]
  rfl

end Published2.SL2RepRing.Sanity
