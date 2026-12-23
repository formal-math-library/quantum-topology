import Canon.Lemmas.Links3.Manifold3.DrillingEmbedding
import Canon.Published3.Manifold3.Drilling
import Canon.Published3.Manifold3.TorusEnds.Sanity

/-!
# Tests for `Canon.Published3.Manifold3.Drilling`

* The drilled manifold is the complement of the link, with the orientation of the manifold.
* The end at a component converges to it; its first circle runs along the component and the second
  one around it.  The ends of the manifold remain, above the solid tori.
* The 3-sphere drilled along a great circle is the open solid torus with its end.
* A manifold is drilled from another one exactly when it embeds in it as the complement of the link,
  with its orientation and its ends; the heights on the ends do not matter.  No closed manifold is
  drilled along a link which is not empty.
-/

namespace Published3.DrillingSanity

open Set Filter
open scoped Manifold ContDiff Topology

universe u v w x

variable {ι : Type v} {M : TorusEndedManifold.{u} ι} {n : ℕ} (F : M.FramedLink n)

/-- The drilled manifold is the complement of the link. -/
theorem range_incl : range F.incl = F.link.carrierᶜ :=
  Subtype.range_val

/-- It has the orientation of the manifold. -/
theorem preserves_val : F.drill.orientation.Preserves M.orientation
    (fun y : F.drill.carrier => (y : F.link.complement).1) :=
  F.preserves_incl

/-- The end at a component: at every height the first circle runs along the component, at a distance
`r` from it, and the second circle runs around it. -/
theorem exists_incl_torusEnd_inl (i : Fin n) (t : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ (a : ℝ) (z : Circle),
      F.incl (F.drill.torusEnd (.inl i) ((Circle.exp a, z), t)) = F.tube i (a, r • (z : ℂ)) :=
  ⟨Real.exp (-(F.height + Real.exp t)), Real.exp_pos _, Real.exp_lt_one_iff.2
    (neg_neg_of_pos (add_pos_of_nonneg_of_pos F.height_nonneg (Real.exp_pos t))),
    fun a z => F.endMap_inl i a z _⟩

/-- The end at a component converges to this component. -/
theorem tendsto_incl_torusEnd (i : Fin n) (a : ℝ) (z : Circle) :
    Tendsto (fun t => F.incl (F.drill.torusEnd (.inl i) ((Circle.exp a, z), t))) atTop
      (𝓝 (F.link i a)) := by
  refine Tendsto.congr (fun t => (F.endMap_inl i a z _).symm) ?_
  rw [← F.tube.core]
  refine ((F.tube.continuous i).tendsto _).comp (tendsto_const_nhds.prodMk_nhds ?_)
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_atTop_add_const_left _ F.height Real.tendsto_exp_atTop)).smul_const (z : ℂ)

/-- The ends of the manifold remain, above the height of the solid tori. -/
theorem incl_torusEnd_inr (j : ι) (p : (Circle × Circle) × ℝ) :
    F.incl (F.drill.torusEnd (.inr j) p) = M.torusEnd j (p.1, F.height + Real.exp p.2) :=
  rfl

/-- In a closed manifold the ends of the drilled manifold begin at the height zero. -/
theorem height_eq_zero [IsEmpty ι] : F.height = 0 := by
  simp [TorusEndedManifold.FramedLink.height]

/-- The 3-sphere drilled along a great circle is the open solid torus, with the same end. -/
theorem exists_drill_eq_greatCircleComplement :
    ∃ (N : Manifold.OrientedManifold.{0} (𝓡 3)) (_ : CompactSpace N.carrier)
      (G : (TorusEndedManifold.ofClosed N).FramedLink 1)
      (h : G.drill.toOrientedManifold = greatCircleComplement.toOrientedManifold),
      ∀ q t, h ▸ G.drill.torusEnd (.inl 0) (q, t) =
        greatCircleComplement.torusEnd () (q, Real.exp t) := by
  let N : Manifold.OrientedManifold.{0} (𝓡 3) :=
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
  have : CompactSpace N.carrier :=
    inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  let G : (TorusEndedManifold.ofClosed N).FramedLink 1 :=
    ⟨Knot.SphereTube.greatCircle, Knot.SphereTube.tube 0⟩
  refine ⟨N, this, G, rfl, fun q t => Subtype.ext ?_⟩
  change G.endMap (.inl 0) (q, G.height + Real.exp t) = G.endMap (.inl 0) (q, Real.exp t)
  rw [height_eq_zero, zero_add]

/-! ### Drillings -/

variable {F} {κ : Type w} {E : TorusEndedManifold.{x} κ}

/-- A drilling embeds the drilled manifold with its orientation. -/
theorem preserves_of_drilling (D : TorusEndedManifold.Drilling F E) :
    E.orientation.Preserves M.orientation (fun y => (D.toFun y : F.link.complement).1) := fun y =>
  (F.preserves_incl _).comp (D.preserves y)
    ((F.isLocalDiffeomorph_incl _).mdifferentiableAt (by simp))
    (D.toDiffeomorph.mdifferentiable (by simp) y)

/-- It takes the end at a component to an end which converges to this component. -/
theorem tendsto_of_drilling (D : TorusEndedManifold.Drilling F E) (i : Fin n) (a : ℝ) (z : Circle) :
    Tendsto (fun t => (D.toFun (E.torusEnd (D.endEquiv (.inl i)) ((Circle.exp a, z), t)) :
      F.link.complement).1) atTop (𝓝 (F.link i a)) := by
  obtain ⟨h, hh, hD⟩ := D.exists_apply_torusEnd (.inl i)
  refine ((tendsto_incl_torusEnd F i a z).comp hh).congr' ?_
  filter_upwards [hD] with t ht
  exact congrArg F.incl (ht _).symm

/-- The complement of the link is drilled. -/
theorem nonempty_drilling_drill : Nonempty (TorusEndedManifold.Drilling F F.drill) :=
  ⟨{ Diffeomorph.refl (𝓡 3) F.drill.carrier ∞ with
     preserves := .id _
     endEquiv := .refl _
     exists_apply_torusEnd := fun _ => ⟨id, tendsto_id, .of_forall fun _ _ => rfl⟩ }⟩

/-- A manifold is drilled when it embeds in `M` onto the complement of the link, preserving the
orientation and with the ends in their places, whatever the heights. -/
theorem nonempty_drilling_iff : Nonempty (TorusEndedManifold.Drilling F E) ↔
    ∃ f : E.carrier → M.carrier, Function.Injective f ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f ∧
      E.orientation.Preserves M.orientation f ∧ range f = F.link.carrierᶜ ∧
      ∃ e : Fin n ⊕ ι ≃ κ, ∀ x, ∃ h : ℝ → ℝ, Tendsto h atTop atTop ∧
        ∀ᶠ t in atTop, ∀ q, f (E.torusEnd (e x) (q, t)) = F.endMap x (q, h t) := by
  constructor
  · rintro ⟨D⟩
    refine ⟨F.incl ∘ D.toFun, Subtype.val_injective.comp D.injective,
      fun y => (D.toDiffeomorph.isLocalDiffeomorph y).comp _ _ (F.isLocalDiffeomorph_incl _),
      preserves_of_drilling D, (D.surjective.range_comp F.incl).trans (range_incl F),
      D.endEquiv, fun x => ?_⟩
    obtain ⟨h, hh, hD⟩ := D.exists_apply_torusEnd x
    exact ⟨fun t => F.height + Real.exp (h t), tendsto_atTop_add_const_left _ _
      (Real.tendsto_exp_atTop.comp hh), hD.mono fun t ht q => congrArg F.incl (ht q)⟩
  · rintro ⟨f, hinj, hf, ho, hr, e, he⟩
    exact ⟨.ofEmbedding f hinj hf ho hr e he⟩

/-- The number of ends goes up by the number of components. -/
theorem card_eq_of_drilling (D : TorusEndedManifold.Drilling F E) :
    Nat.card κ = n + Nat.card ι := by
  have := M.finite_ends
  rw [← Nat.card_congr D.endEquiv, Nat.card_sum, Nat.card_fin]

/-- A closed manifold is not drilled, unless the link is empty. -/
theorem eq_zero_of_drilling [CompactSpace E.carrier] (D : TorusEndedManifold.Drilling F E) :
    n = 0 := by
  have := TorusEndsSanity.isEmpty_of_compactSpace E
  have h := D.endEquiv.isEmpty
  exact Nat.eq_zero_of_not_pos fun hn => h.elim (.inl ⟨0, hn⟩)

end Published3.DrillingSanity
