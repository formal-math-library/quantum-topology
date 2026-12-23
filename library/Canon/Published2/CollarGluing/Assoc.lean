import Canon.Lemmas.Links2.CollarGluing.Assoc

/-!
# Gluing along collars is associative

Let `Y` be a face of the manifolds `X₁` and `X₂`, and let `Y'` be a face of `X₂` and `X₃` that is
disjoint from `Y` in `X₂`. The three manifolds can be glued in two ways, to `(X₁ ∪ X₂) ∪ X₃` and to
`X₁ ∪ (X₂ ∪ X₃)`. When the same collars are used near `Y` and near `Y'`, the change of brackets is
a diffeomorphism.

## Main definitions

* `Published2.CollarGluing.IsRebracketing c c' l r`: the gluings `l` and `r` are the two ways to
  glue three manifolds in a row, with the collars of `c` and `c'`.
* `Published2.CollarGluing.assoc`: the diffeomorphism `(X₁ ∪ X₂) ∪ X₃ → X₁ ∪ (X₂ ∪ X₃)`.
-/

noncomputable section

namespace Published2.CollarGluing

open Set Topology Manifold
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {J' : ModelWithCorners ℝ E'' H''}
  {X₁ X₂ X₃ Y Y' : Type*} [TopologicalSpace X₁] [ChartedSpace H X₁] [IsManifold I ∞ X₁]
  [TopologicalSpace X₂] [ChartedSpace H X₂] [IsManifold I ∞ X₂]
  [TopologicalSpace X₃] [ChartedSpace H X₃] [IsManifold I ∞ X₃]
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace H'' Y'] [IsManifold J' ∞ Y']

/-- Three manifolds `X₁`, `X₂`, `X₃` glued in a row in the two possible ways. The gluings `c`, of
`X₁` and `X₂` along `Y`, and `c'`, of `X₂` and `X₃` along `Y'`, are given by collars. The gluings
`l`, of `X₁ ∪ X₂` and `X₃` along `Y'`, and `r`, of `X₁` and `X₂ ∪ X₃` along `Y`, use these collars
again, at least near `Y'` and near `Y`.

See more: lurie-classification-tft-cobordism-hypothesis p.10 -/
structure IsRebracketing (c : CollarGluing I J X₁ X₂ Y) (c' : CollarGluing I J' X₂ X₃ Y')
    (l : CollarGluing I J' c.Space X₃ Y') (r : CollarGluing I J X₁ c'.Space Y) : Prop where
  /-- Near `Y'`, the collar in `X₁ ∪ X₂` is the collar in `X₂`. -/
  left_left : ∀ y, ∀ᶠ p in 𝓝 (0, y), l.left p = c.inr (c'.left p)
  /-- Near `Y'`, both gluings use the same collar in `X₃`. -/
  left_right : ∀ y, ∀ᶠ p in 𝓝 (0, y), l.right p = c'.right p
  /-- Near `Y`, both gluings use the same collar in `X₁`. -/
  right_left : ∀ y, ∀ᶠ p in 𝓝 (0, y), r.left p = c.left p
  /-- Near `Y`, the collar in `X₂ ∪ X₃` is the collar in `X₂`. -/
  right_right : ∀ y, ∀ᶠ p in 𝓝 (0, y), r.right p = c'.inl (c.right p)

variable {c : CollarGluing I J X₁ X₂ Y} {c' : CollarGluing I J' X₂ X₃ Y'}
  {l : CollarGluing I J' c.Space X₃ Y'} {r : CollarGluing I J X₁ c'.Space Y}

/-- The bijection `(X₁ ∪ X₂) ∪ X₃ → X₁ ∪ (X₂ ∪ X₃)` that is the identity on `X₁`, on `X₂` and on
`X₃`. -/
private def assocEquiv (h : IsRebracketing c c' l r) : l.Space ≃ r.Space where
  toFun := GluedSpace.desc
    (GluedSpace.desc r.inl (fun x => r.inr (c'.inl x)) fun y => by
      rw [← (h.right_right y).self_of_nhds, ← r.inl_left_zero, (h.right_left y).self_of_nhds])
    (fun x => r.inr (c'.inr x)) fun y => by
      rw [(h.left_left y).self_of_nhds, (h.left_right y).self_of_nhds, ← c'.inl_left_zero]
      rfl
  invFun := GluedSpace.desc (fun x => l.inl (c.inl x))
    (GluedSpace.desc (fun x => l.inl (c.inr x)) l.inr fun y => by
      rw [← (h.left_left y).self_of_nhds, l.inl_left_zero, (h.left_right y).self_of_nhds])
    fun y => by
      rw [(h.right_left y).self_of_nhds, (h.right_right y).self_of_nhds, c.inl_left_zero]
      rfl
  left_inv p := by
    rcases l.exists_inl_or_inr p with ⟨q, rfl⟩ | ⟨x, rfl⟩
    · rcases c.exists_inl_or_inr q with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rfl
    · rfl
  right_inv p := by
    rcases r.exists_inl_or_inr p with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · rfl
    · rcases c'.exists_inl_or_inr q with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rfl

/-- **Gluing along collars is associative.** For three manifolds `X₁`, `X₂`, `X₃` glued in a row
along `Y` and `Y'`, this is the diffeomorphism `(X₁ ∪ X₂) ∪ X₃ → X₁ ∪ (X₂ ∪ X₃)` that is the
identity on `X₁`, on `X₂` and on `X₃`. Both sides use the same collars near `Y` and near `Y'`.

See more: lurie-classification-tft-cobordism-hypothesis p.10 -/
def assoc (h : IsRebracketing c c' l r) : l.Space ≃ₘ⟮I, I⟯ r.Space :=
  (isLocalDiffeomorph_of_rebracket h.left_left h.left_right h.right_left h.right_right
    (f := assocEquiv h) (fun _ => rfl) (fun _ => rfl) fun _ => rfl).diffeomorphOfBijective
    (assocEquiv h).bijective

end Published2.CollarGluing
