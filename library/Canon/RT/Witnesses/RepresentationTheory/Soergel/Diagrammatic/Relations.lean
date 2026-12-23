import Canon.RepresentationTheory.Soergel.Diagrammatic.Relations
import Canon.RepresentationTheory.Soergel.Diagrammatic.Relations.Sanity


open Module CategoryTheory MonoidalCategory CoxeterMatrix SoergelRelationsSanity

noncomputable section

namespace RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Relations

attribute [local instance] CategoryTheory.endofunctorMonoidalCategory

variable {M : ModuleCat.{0} Q}

theorem assoc_aux (a d g f : M) :
    α • (α • (a - d) - α • (g - f)) = α • (α • (a - g) - σ α • (f - d)) := by
  rw [σ_α, neg_smul, sub_neg_eq_add, ← smul_sub, ← smul_add]
  congr 2
  abel

theorem αα (m : M) : α • α • m = m := by
  rw [smul_smul, α_mul_α, one_smul]

theorem σαα (m : M) : σ α • (0 - α • m) = m := by
  rw [σ_α, zero_sub, smul_neg, neg_smul, neg_neg, αα]

theorem ασα (m : M) : α • (0 - σ α • m) = m := by
  rw [σ_α, zero_sub, neg_smul, neg_neg, αα]

theorem αα0 (m : M) : α • (α • m - 0) = m := by
  rw [sub_zero, αα]

theorem frobeniusRelations_gensA1 : gensA1.FrobeniusRelations 0 := by
  constructor
  case assoc =>
    ext M y
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact assoc_aux y.1.1.1 (un (un y.1.2).2) (un (un y.2).2).1 (un (un y.2).1.2)
    · exact assoc_aux (un y.2).1.1 (un (un (un y.2).2).2) (un y.1.2).1 (un y.1.1.2)
  case unit =>
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact αα0 x.1
    · exact αα0 (un x.2)
  case unit' =>
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact αα0 x.1
    · exact ασα (un x.2)
  case zigzag =>
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact αα0 x.1
    · exact σαα (un x.2)
  case zigzag' =>
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact αα0 x.1
    · exact ασα (un x.2)
  case merge_twist =>
    ext M x
    refine Prod.ext (Prod.ext ?_ (ext_tw _ _ ?_)) (ext_tw _ _ (Prod.ext ?_ (ext_tw _ _ ?_)))
    · exact αα0 x.1
    · exact ασα (un x.2)
    · exact ασα (un x.2)
    · exact αα0 x.1
  case merge_twist' =>
    ext M x
    refine Prod.ext (Prod.ext ?_ (ext_tw _ _ ?_)) (ext_tw _ _ (Prod.ext ?_ (ext_tw _ _ ?_)))
    · exact αα0 x.1
    · exact σαα (un x.2)
    · exact αα0 (un x.2)
    · exact σαα x.1
  all_goals rfl

theorem dotRelations_gensA1 : gensA1.DotRelations dc1A1_hP 0 := by
  constructor
  · ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change α • x.1 = jQ (xc 0) • x.1 - jQ (xc 1) • x.1
      rw [jQ_x0, jQ_x1, ← sub_smul]
      congr 1
      ext <;> simp [α]
    · change (0 : M) = jQ (xc 0) • un x.2 - σ (jQ (xc 1)) • un x.2
      rw [jQ_x0, jQ_x1]
      exact (sub_self _).symm
  · refine end_ext fun M m ↦ ?_
    change α • m = jQ (xc 0) • m - jQ (xc 1) • m
    rw [jQ_x0, jQ_x1, ← sub_smul]
    congr 1
    ext <;> simp [α]

theorem slideRelations_gensA1 : gensA1.PolynomialSlideRelations dc1A1_hP 0 := by
  refine ⟨?_, ?_, fun j h0 h1 ↦ ?_⟩
  · ext M x
    refine Prod.ext rfl (ext_tw _ _ ?_)
    change jQ (xc 0 + xc 1) • un x.2 = σ (jQ (xc 0 + xc 1)) • un x.2
    rw [map_add, jQ_x0, jQ_x1]
    congr 1
    ext <;> simp [σ]
  · ext M x
    refine Prod.ext rfl (ext_tw _ _ ?_)
    change jQ (xc 0 * xc 1) • un x.2 = σ (jQ (xc 0 * xc 1)) • un x.2
    rw [map_mul, jQ_x0, jQ_x1]
    congr 1
    ext <;> simp [σ]
  · fin_cases j <;> simp_all

end RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Relations
