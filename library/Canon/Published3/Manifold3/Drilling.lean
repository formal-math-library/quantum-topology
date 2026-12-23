/-
The complement of a framed link in a 3-manifold with torus ends.
-/
import Canon.Lemmas.Links3.Manifold3.EndHeights
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Published3.Manifold3.FramedLink

/-!
# Drilling

A link can be removed from an oriented 3-manifold with torus ends.  A tubular neighbourhood of the
link, a solid torus around each component, makes its complement a manifold with torus ends: each
component leaves one new end, the solid torus around it less its core.

## Main definitions

* `Published3.TorusEndedManifold.FramedLink.drill`: the complement of a framed link.
* `Published3.TorusEndedManifold.Drilling F E`: identifications of `E` with that complement.
-/

open Filter Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.TorusEndedManifold

universe u v w x

variable {ι : Type v} {M : TorusEndedManifold.{u} ι} {n : ℕ}

namespace FramedLink

variable (F : M.FramedLink n)

/-- The ends of the complement of a framed link.  The solid torus around the `i`-th component less
its core is a thickened torus: the first circle is the direction of the component, the second one
is the direction around it, and the distance from the component is `e⁻ᵗ` for the real coordinate
`t`.  The other ends are those of the manifold. -/
def endMap : Fin n ⊕ ι → (Circle × Circle) × ℝ → M.carrier
  | .inl i, p => F.tube i (Complex.arg (p.1.1 : ℂ), Real.exp (-p.2) • (p.1.2 : ℂ))
  | .inr j, p => M.torusEnd j p

/-- The height above which the ends of the complement are disjoint: it is the least upper bound of
zero and the heights at which the ends of the manifold meet the closed solid tori of radius one. -/
def height : ℝ := sSup (insert 0 {t | ∃ j q, M.torusEnd j (q, t) ∈ F.tube.closedTube})

theorem bddAbove_height :
    BddAbove (insert 0 {t | ∃ j q, M.torusEnd j (q, t) ∈ F.tube.closedTube}) :=
  (M.bddAbove_height F.tube.isCompact_closedTube).insert 0

theorem height_nonneg : 0 ≤ F.height := le_csSup F.bddAbove_height (mem_insert _ _)

theorem torusEnd_notMem_closedTube {j : ι} {p : (Circle × Circle) × ℝ} (hp : F.height < p.2) :
    M.torusEnd j p ∉ F.tube.closedTube := fun h =>
  hp.not_ge (le_csSup F.bddAbove_height (.inr ⟨j, p.1, h⟩))

theorem endMap_inl (i : Fin n) (a : ℝ) (z : Circle) (t : ℝ) :
    F.endMap (.inl i) ((Circle.exp a, z), t) = F.tube i (a, Real.exp (-t) • (z : ℂ)) :=
  F.tube.apply_arg_exp i a _

theorem endMap_inl_mem_closedTube {i : Fin n} {p : (Circle × Circle) × ℝ} (hp : F.height < p.2) :
    F.endMap (.inl i) p ∈ F.tube.closedTube := by
  refine mem_iUnion.2 ⟨i, _, ⟨mem_univ _, ?_⟩, rfl⟩
  rw [mem_closedBall_zero_iff, Knot.Tube.norm_exp_neg_smul, Real.exp_le_one_iff, neg_nonpos]
  exact F.height_nonneg.trans hp.le

theorem endMap_mem_complement : ∀ x p, F.height < p.2 → F.endMap x p ∈ F.link.complement
  | .inl i, p, _ => Knot.Tube.puncture_mem (F.endMap_inl i) p
  | .inr _, _, hp => (F.link.mem_complement _).2 fun i a h => F.torusEnd_notMem_closedTube hp <|
      mem_iUnion.2 ⟨i, (a, 0), ⟨mem_univ _, by simp⟩, (F.tube.core i a).trans h⟩

theorem endMap_injective : ∀ x y p q, F.height < p.2 → F.height < q.2 →
    F.endMap x p = F.endMap y q → x = y ∧ p = q
  | .inl i, .inl j, _, _, _, _, h => by
    obtain ⟨rfl, rfl⟩ := Knot.Tube.puncture_injective (F.endMap_inl i) (F.endMap_inl j) h
    exact ⟨rfl, rfl⟩
  | .inl _, .inr _, _, _, hp, hq, h =>
    (F.torusEnd_notMem_closedTube hq (h ▸ F.endMap_inl_mem_closedTube hp)).elim
  | .inr _, .inl _, _, _, hp, hq, h =>
    (F.torusEnd_notMem_closedTube hp (h ▸ F.endMap_inl_mem_closedTube hq)).elim
  | .inr i, .inr j, p, q, _, _, h => by
    obtain ⟨rfl, rfl⟩ := M.injective_torusEnd i j p q h
    exact ⟨rfl, rfl⟩

theorem isLocalDiffeomorph_endMap :
    ∀ x, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (F.endMap x)
  | .inl i => Knot.Tube.isLocalDiffeomorph_puncture (F.endMap_inl i)
  | .inr j => M.isLocalDiffeomorph_torusEnd j

theorem isClosed_preimage_endMap {c : ℝ} (hc : 0 ≤ c) :
    ∀ x, IsClosed ((↑) ⁻¹' (F.endMap x '' {p | c ≤ p.2}) : Set F.link.complement)
  | .inl i => Knot.Tube.isClosed_preimage_image_height (F.endMap_inl i) hc
  | .inr j => (M.isClosed_image_height j hc).preimage continuous_subtype_val

theorem isCompact_preimage_compl_endMap (c : ℝ) :
    IsCompact ((↑) ⁻¹' (⋃ x, F.endMap x '' {p | c < p.2})ᶜ : Set F.link.complement) := by
  convert Knot.Tube.isCompact_preimage_diff_height F.endMap_inl (M.isCompact_compl_height c) c
    using 2
  rw [iUnion_sum, compl_union, inter_comm]
  rfl

/-- The drilled manifold: the complement of the framed link `F` in `M`, with the orientation of
`M`.  It is a manifold with torus ends, one at each component of the link, and those of `M`, all of
them taken from a height on above which they are disjoint.

See more: thurston-gt3m-notes p.9
Convention: the manifold may be any oriented 3-manifold with torus ends, in place of the 3-sphere, and the framing of the link parametrises the new ends. -/
def drill : TorusEndedManifold.{u} (Fin n ⊕ ι) where
  carrier := F.link.complement
  secondCountableTopology :=
    inferInstanceAs (SecondCountableTopology ↥(F.link.complement : Set M.carrier))
  orientation := M.orientation.restrictOpens F.link.complement
  finite_ends := by
    have := M.finite_ends
    infer_instance
  torusEnd x p := ⟨F.endMap x (raise F.height p), F.endMap_mem_complement x _ (lt_raise _ p)⟩
  injective_torusEnd x y p q h := by
    obtain ⟨rfl, hpq⟩ := F.endMap_injective x y _ _ (lt_raise _ p) (lt_raise _ q)
      (congrArg Subtype.val h)
    exact ⟨rfl, raise_injective _ hpq⟩
  isLocalDiffeomorph_torusEnd x p := Manifold.isLocalDiffeomorphAt_of_comp_left
    Subtype.val_injective (Manifold.isLocalDiffeomorph_subtype_val _ _)
    ((isLocalDiffeomorph_raise F.height p).comp _ _ (F.isLocalDiffeomorph_endMap x _))
  isClosed_image_torusEnd x := by
    convert F.isClosed_preimage_endMap (add_nonneg F.height_nonneg zero_le_one) x using 1
    rw [← image_raise_le, ← image_comp]
    ext y
    simp [Subtype.ext_iff]
  isCompact_compl := by
    convert F.isCompact_preimage_compl_endMap (F.height + 1) using 1
    simp only [← image_raise_lt, ← image_comp]
    ext y
    simp [Subtype.ext_iff]

end FramedLink

/-- A drilling: an identification of the manifold `E` with the complement of the framed link `F`
in `M`.  It is a diffeomorphism of `E` onto this complement, hence an open embedding of `E` in `M`,
which preserves the orientation and takes the ends of `E` to those of the complement: the tori far
out on an end are matched by their parametrisations, whatever their heights.

See more: thurston-gt3m-notes p.9
Convention: the source removes a link from the 3-sphere; here M is any oriented 3-manifold with torus ends, and the identification of E with the complement is kept as data, with the parametrised ends matched far out, up to the height. -/
structure Drilling (F : M.FramedLink n) {κ : Type w} (E : TorusEndedManifold.{x} κ) extends
    E.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ F.drill.carrier where
  /-- It preserves the orientation. -/
  preserves : E.orientation.Preserves F.drill.orientation toFun
  /-- The ends at the components and the ends of `M`, as ends of `E`. -/
  endEquiv : Fin n ⊕ ι ≃ κ
  /-- It takes ends to ends: the torus at a large height `t` to the torus at a height `h t`. -/
  exists_apply_torusEnd (x : Fin n ⊕ ι) : ∃ h : ℝ → ℝ, Tendsto h atTop atTop ∧
    ∀ᶠ t in atTop, ∀ q, toFun (E.torusEnd (endEquiv x) (q, t)) = F.drill.torusEnd x (q, h t)

end Published3.TorusEndedManifold
