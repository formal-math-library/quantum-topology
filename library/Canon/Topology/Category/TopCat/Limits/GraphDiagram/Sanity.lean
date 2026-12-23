import Canon.Topology.Category.TopCat.Limits.GraphDiagram

universe u u₁ v₁ u₂

open CategoryTheory

namespace TopCat

/-- Helper graph: one vertex with a single loop. -/
def OneLoop : Type := Unit

/-- Helper quiver structure on `OneLoop`: exactly one edge from the vertex to itself. -/
instance : Quiver OneLoop := ⟨fun _ _ => Unit⟩

/-- Helper diagram over `OneLoop`: the real line, with the loop acting by the shift `x ↦ x + 1`
(which has no fixed point). -/
abbrev shiftLoop : OneLoop ⥤q TopCat.{0} where
  obj _ := TopCat.of ℝ
  map _ := TopCat.ofHom ⟨fun x : ℝ => x + 1, continuous_id.add continuous_const⟩

section DiagramLimit

variable {Γ : Type u₁} [Quiver.{v₁} Γ] (X : Γ ⥤q TopCat.{u})

/-- Degenerate case: over a graph without edges, the limit is homeomorphic to the product of the
vertex spaces.
Catalogue: ht-def-inverse-limit. -/
theorem DiagramLimit.nonempty_homeomorph_pi_of_isEmpty (hΓ : ∀ v w : Γ, IsEmpty (v ⟶ w)) :
    Nonempty (DiagramLimit X ≃ₜ ∀ v, X.obj v) :=
  ⟨{ toFun := fun x => x.1
     invFun := fun x => Subtype.mk x fun v w e => ((hΓ v w).false e).elim
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     continuous_toFun := continuous_subtype_val
     continuous_invFun := continuous_id.subtype_mk _ }⟩

/-- The limit of the shift loop `x ↦ x + 1` on `ℝ` is empty. A point of the limit would
be a fixed point of the shift, so a limit that forgets the edge condition would be `ℝ` instead.
Catalogue: ht-def-inverse-limit. -/
theorem DiagramLimit.isEmpty_shiftLoop : IsEmpty (DiagramLimit shiftLoop) :=
  ⟨fun x => by
    have h : (x.1 () : ℝ) + 1 = x.1 () := x.2 (v := ()) (w := ()) ()
    simp at h⟩

/-- Universal property (existence half): continuous maps `g v : Z → X v` that are compatible
with every edge map give a continuous map `Z → lim X` whose components are the `g v`.
Catalogue: ht-def-inverse-limit. -/
theorem DiagramLimit.exists_continuous_lift {Z : Type u₂} [TopologicalSpace Z]
    (g : ∀ v, C(Z, X.obj v))
    (hg : ∀ ⦃v w : Γ⦄ (e : v ⟶ w) (z : Z), (X.map e).hom (g v z) = g w z) :
    ∃ h : C(Z, DiagramLimit X), ∀ v z, DiagramLimit.π X v (h z) = g v z :=
  ⟨⟨fun z => (Subtype.mk (fun v => g v z) fun _ _ e => hg e z : DiagramLimit X),
    (continuous_pi fun v => (g v).continuous).subtype_mk _⟩, fun _ _ => rfl⟩

end DiagramLimit

section HomotopyLimit

variable {Γ : Type u₁} [Quiver.{v₁} Γ] (X : Γ ⥤q TopCat.{u})

/-- `lim X` sits inside `∇X` as the points whose paths are all constant: sending `x` to `x` with
constant paths is a continuous injective map `lim X → ∇X`.
Catalogue: ht-def-homotopy-limit-4. -/
theorem HomotopyLimit.exists_continuous_injective_of_diagramLimit :
    ∃ c : C(DiagramLimit X, HomotopyLimit X), Function.Injective c ∧
      (∀ x v, (c x).pt v = DiagramLimit.π X v x) ∧
      ∀ x (v w : Γ) (e : v ⟶ w) (t : unitInterval), (c x).path e t = DiagramLimit.π X w x := by
  refine ⟨⟨fun x => ⟨x.1, fun v w e => (Path.refl (x.1 w)).cast (x.2 e) rfl⟩, ?_⟩,
    fun x y h => Subtype.ext (congrArg HomotopyLimit.pt h), fun _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩
  exact continuous_induced_rng.2 (Continuous.prodMk continuous_subtype_val
    (continuous_pi fun v => continuous_pi fun w => continuous_pi fun _ =>
      ContinuousMap.continuous_const'.comp ((continuous_apply w).comp continuous_subtype_val)))

/-- The homotopy limit of the shift loop `x ↦ x + 1` on `ℝ` is nonempty (the point `0`
with the path `t ↦ 1 - t` from `0 + 1` to `0`), although the limit is empty. So `∇X` is not
`lim X`.
Catalogue: ht-def-homotopy-limit-4. -/
theorem HomotopyLimit.nonempty_shiftLoop : Nonempty (HomotopyLimit shiftLoop) :=
  ⟨{ pt := fun _ => (0 : ℝ)
     path := fun _ _ _ =>
       { toFun := fun t => 1 - (t : ℝ)
         continuous_toFun := continuous_const.sub continuous_subtype_val
         source' := by simp
         target' := by simp } }⟩

/-- Both ends of every path are constrained: if the target `X w` of an edge `e : v ⟶ w` is
discrete, every point of `∇X` satisfies `f_e(x_v) = x_w`, since a path in a discrete space is
constant.
Catalogue: ht-def-homotopy-limit-4. -/
theorem HomotopyLimit.map_pt_eq_of_discreteTopology (p : HomotopyLimit X) {v w : Γ} (e : v ⟶ w)
    [DiscreteTopology (X.obj w)] : (X.map e).hom (p.pt v) = p.pt w :=
  ((p.path e).source.symm.trans
    (PreconnectedSpace.constant inferInstance (p.path e).continuous)).trans (p.path e).target

end HomotopyLimit

end TopCat
