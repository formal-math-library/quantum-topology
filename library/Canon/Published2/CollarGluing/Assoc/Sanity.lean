import Canon.Published2.CollarGluing.Assoc
import Canon.Published2.CollarGluing.Sanity

/-!
# Tests for the associativity of gluing along collars
-/

namespace Published2.CollarGluing.AssocSanity

open Set Function Topology Manifold
open scoped ContDiff
open CollarGluingSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {J' : ModelWithCorners ℝ E'' H''}
  {X₁ X₂ X₃ Y Y' : Type*} [TopologicalSpace X₁] [ChartedSpace H X₁] [IsManifold I ∞ X₁]
  [TopologicalSpace X₂] [ChartedSpace H X₂] [IsManifold I ∞ X₂]
  [TopologicalSpace X₃] [ChartedSpace H X₃] [IsManifold I ∞ X₃]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace H'' Y'] [IsManifold J' ∞ Y']
  {c : CollarGluing I J X₁ X₂ Y} {c' : CollarGluing I J' X₂ X₃ Y'}
  {l : CollarGluing I J' c.Space X₃ Y'} {r : CollarGluing I J X₁ c'.Space Y}

/-- The change of brackets is the identity on each of the three manifolds. -/
theorem assoc_apply (h : IsRebracketing c c' l r) :
    (∀ x, assoc h (l.inl (c.inl x)) = r.inl x) ∧
      (∀ x, assoc h (l.inl (c.inr x)) = r.inr (c'.inl x)) ∧
        ∀ x, assoc h (l.inr x) = r.inr (c'.inr x) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The change of brackets is the only map that is the identity on each of the three manifolds. -/
theorem eq_assoc (h : IsRebracketing c c' l r) {f : l.Space → r.Space}
    (f₁ : ∀ x, f (l.inl (c.inl x)) = r.inl x) (f₂ : ∀ x, f (l.inl (c.inr x)) = r.inr (c'.inl x))
    (f₃ : ∀ x, f (l.inr x) = r.inr (c'.inr x)) : f = assoc h := by
  funext p
  rcases l.exists_inl_or_inr p with ⟨q, rfl⟩ | ⟨x, rfl⟩
  · rcases c.exists_inl_or_inr q with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact f₁ x
    · exact f₂ x
  · exact f₃ x

/-- The inverse of the change of brackets. -/
theorem assoc_symm_apply (h : IsRebracketing c c' l r) :
    (∀ x, (assoc h).symm (r.inl x) = l.inl (c.inl x)) ∧
      (∀ x, (assoc h).symm (r.inr (c'.inl x)) = l.inl (c.inr x)) ∧
        ∀ x, (assoc h).symm (r.inr (c'.inr x)) = l.inr x :=
  ⟨fun x => (assoc h).symm_apply_apply (l.inl (c.inl x)),
    fun x => (assoc h).symm_apply_apply (l.inl (c.inr x)),
    fun x => (assoc h).symm_apply_apply (l.inr x)⟩

/-- If the collars of `Y` and `Y'` in the middle manifold do not meet, the three manifolds can be
glued in both ways. -/
theorem exists_isRebracketing (c : CollarGluing I J X₁ X₂ Y) (c' : CollarGluing I J' X₂ X₃ Y')
    (h : Disjoint (range c.right) (range c'.left)) :
    ∃ (l : CollarGluing I J' c.Space X₃ Y') (r : CollarGluing I J X₁ c'.Space Y),
      IsRebracketing c c' l r := by
  have hne : ∀ p q, c.right p ≠ c'.left q := fun p q hpq =>
    disjoint_left.1 h ⟨p, rfl⟩ ⟨q, hpq.symm⟩
  refine ⟨⟨c.inr ∘ c'.left, c'.right, fun p => ?_, c'.isLocalDiffeomorph_right,
    c.injective_inr.comp c'.injective_left, c'.injective_right, ?_, c'.isClosed_right⟩,
    ⟨c.left, c'.inl ∘ c.right, c.isLocalDiffeomorph_left, fun p => ?_, c.injective_left,
      c'.injective_inl.comp c.injective_right, c.isClosed_left, ?_⟩,
    ⟨fun _ => .of_forall fun _ => rfl, fun _ => .of_forall fun _ => rfl,
      fun _ => .of_forall fun _ => rfl, fun _ => .of_forall fun _ => rfl⟩⟩
  · exact (c'.isLocalDiffeomorph_left p).comp I c.Space
      (c.isLocalDiffeomorphAt_inr fun ⟨y, hy⟩ => hne _ _ hy)
  · have := c.isClosedEmbedding_inr.isClosedMap _ c'.isClosed_left
    rwa [← range_comp] at this
  · exact (c.isLocalDiffeomorph_right p).comp I c'.Space
      (c'.isLocalDiffeomorphAt_inl fun ⟨y, hy⟩ => hne _ _ hy.symm)
  · have := c'.isClosedEmbedding_inl.isClosedMap _ c.isClosed_right
    rwa [← range_comp] at this

/-- For instance, three composable bordisms can be glued in both ways. -/
theorem exists_isRebracketing_bordism {m : ℕ} {M N P Q : BordismB.ClosedOrientedManifold m}
    (W₁ : BordismB M N) (W₂ : BordismB N P) (W₃ : BordismB P Q) :
    ∃ l r, IsRebracketing (ofBordisms W₁ W₂) (ofBordisms W₂ W₃) l r :=
  exists_isRebracketing _ _ W₂.disjoint_range

/-- The two faces of the middle manifold along which it is glued are disjoint. -/
theorem disjoint_faces (h : IsRebracketing c c' l r) :
    Disjoint (range fun y => c.right (0, y)) (range fun y => c'.left (0, y)) := by
  rw [disjoint_left]
  rintro _ ⟨y, rfl⟩ ⟨y', hy⟩
  exact left_ne_right h.left_left y y' hy

/-- Three half lines, all glued at their end points, are not glued in a row. -/
theorem not_isRebracketing_halfLines {l r} : ¬ IsRebracketing halfLines halfLines l r := fun h =>
  disjoint_left.1 (disjoint_faces h) ⟨0, rfl⟩ ⟨0, rfl⟩

/-- Only the collars near the faces matter: two ways to glue `X₁ ∪ X₂` and `X₃` that belong to the
same gluings of `X₁` and `X₂` and of `X₂` and `X₃` give diffeomorphic manifolds. -/
theorem exists_diffeomorph {l' : CollarGluing I J' c.Space X₃ Y'}
    (h : IsRebracketing c c' l r) (h' : IsRebracketing c c' l' r) :
    ∃ D : l.Space ≃ₘ⟮I, I⟯ l'.Space,
      (∀ x, D (l.inl x) = l'.inl x) ∧ ∀ x, D (l.inr x) = l'.inr x := by
  refine ⟨(assoc h).trans (assoc h').symm, fun p => ?_, fun x => ?_⟩
  · rcases c.exists_inl_or_inr p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact (assoc_symm_apply h').1 x
    · exact (assoc_symm_apply h').2.1 x
  · exact (assoc_symm_apply h').2.2 x

end Published2.CollarGluing.AssocSanity
