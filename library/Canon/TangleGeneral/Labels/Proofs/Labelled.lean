import Canon.Tangle.Higher.Tang
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.TangleGeneral.PlaneTopology

/-!
# Tangles with labels over the Grassmannian

For a space `P` with a map `a` to the Grassmannian of `(r + e)`-planes of `ℝ^(r+e+n)`, a labelled
tangle is an embedded bordism as in `HigherTangle.Tang`, together with a continuous lift of its
Gauss map through `a`. Maps of label spaces over the Grassmannian act on labelled tangles, and
homotopies of such maps give homotopies on every level, so that a homotopy equivalence over the
Grassmannian gives a levelwise weak equivalence.

## Main definitions

* `TangleGeneral.Labels.LabelledSimplex a k l`: the simplices.
* `TangleGeneral.Labels.Labelled a`: the `(e+n)`-uple simplicial space of labelled tangles.
* `TangleGeneral.Labels.Labelled.map`: the action of a map over the Grassmannian.

## Main results

* `TangleGeneral.Labels.Labelled.mk_map_app_eq`: homotopic maps over the Grassmannian act
  homotopically on every level.
* `TangleGeneral.Labels.Labelled.isWeakEquivalence_map_app`: a homotopy equivalence over the
  Grassmannian acts as a weak equivalence on every level.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

open scoped Manifold ContDiff

attribute [local instance] RealGrassmannian.topology

namespace TangleGeneral.Labels

open HigherBord HigherTangle

/-- The points of the fibres of a family over the extended simplex. -/
abbrev points {r d l : ℕ} (M : Set (Total r d l)) : Type :=
  {q : EuclideanSpace ℝ (Fin r ⊕ Fin d) × ExtSimplex l // q.1 ∈ fibre M q.2}

variable {r e n : ℕ}

/-- An `l`-simplex of tangles with labels in `P`: a family of embedded bordisms whose fibres are
submanifolds, with a continuous label of every point that `a` sends to the normal plane. -/
structure LabelledSimplex {P : Type} [TopologicalSpace P]
    (a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))
    (k : Fin (e + n) → ℕ) (l : ℕ) extends PBordSimplex r n (e + n) k l where
  /-- Every fibre has local equations with values in `ℝ^(r+e)`. -/
  isSubmanifold : ∀ s, ∀ x ∈ fibre M s,
    ∃ F : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) → Fin (r + e) → ℝ,
      IsLocalEquationAt 𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (fibre M s) x F
  /-- The label of a point. -/
  label : C(points M, P)
  /-- The label lies over the normal plane. -/
  toSubmodule_label : ∀ q, (a (label q)).toSubmodule =
    (StableFraming.self (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))).gaussPlane (fibre M q.1.2) q.1.1

namespace LabelledSimplex

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {a' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {k k' : Fin (e + n) → ℕ} {l m : ℕ}

/-- Two simplices with equal families and equal labels are equal. -/
theorem ext_label {σ τ : LabelledSimplex a k l} (h : σ.toPBordSimplex = τ.toPBordSimplex)
    (hL : ∀ q (hq : q ∈ {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l |
      q.1 ∈ fibre σ.M q.2}) (hq' : q.1 ∈ fibre τ.M q.2),
      σ.label ⟨q, hq⟩ = τ.label ⟨q, hq'⟩) : σ = τ := by
  obtain ⟨σ₀, _, L, _⟩ := σ
  obtain ⟨τ₀, _, L', _⟩ := τ
  obtain rfl : σ₀ = τ₀ := h
  obtain rfl : L = L' := ContinuousMap.ext fun q => hL q.1 q.2 q.2
  rfl

/-- The labels may be evaluated at equal points. -/
theorem label_congr (σ : LabelledSimplex a k l) {q q' : points σ.M} (h : q.1 = q'.1) :
    σ.label q = σ.label q' :=
  congrArg σ.label (Subtype.ext h)

/-- The pull back along a map of vertex sets. -/
noncomputable def spatial (f : Fin m.succ → Fin l.succ) (σ : LabelledSimplex a k l) :
    LabelledSimplex a k m where
  toPBordSimplex := σ.toPBordSimplex.spatial f
  isSubmanifold s := σ.isSubmanifold (ExtSimplex.map f s)
  label := σ.label.comp ⟨fun q => ⟨(q.1.1, ExtSimplex.map f q.1.2), q.2⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk ((ExtSimplex.continuous_map f).comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  toSubmodule_label q := σ.toSubmodule_label ⟨(q.1.1, ExtSimplex.map f q.1.2), q.2⟩

/-- The restriction to selected intervals. -/
noncomputable def reindex (g : ∀ i : Fin (e + n), Fin (k' i).succ →o Fin (k i).succ)
    (σ : LabelledSimplex a k l) : LabelledSimplex a k' l where
  toPBordSimplex := σ.toPBordSimplex.reindex g
  isSubmanifold s x hx := (σ.isSubmanifold s x hx.1).imp fun F hF =>
    (isLocalEquationAt_inter_iff
      (isOpen_setOf_mem_boxFamily r (fun i => (σ.I i).reindex (g i)) s) hx.2 F).mpr hF
  label := σ.label.comp ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  toSubmodule_label q :=
    (σ.toSubmodule_label ⟨q.1, q.2.1⟩).trans
      (congrArg (fun T => (Submodule.map _ (Submodule.prod T ⊤))ᗮ) (tangentSpaceAt_inter_of_isOpen
        (isOpen_setOf_mem_boxFamily r (fun i => (σ.I i).reindex (g i)) q.1.2) q.2.2).symm)

/-- Pulling back along the identity changes nothing. -/
theorem spatial_id (σ : LabelledSimplex a k l) : σ.spatial id = σ :=
  ext_label (PBordSimplex.spatial_id _) fun q _ _ =>
    σ.label_congr (Prod.ext rfl (ExtSimplex.map_id q.2))

/-- Pulling back in two steps is pulling back along the composite. -/
theorem spatial_comp {l' : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (l' + 1))
    (σ : LabelledSimplex a k l') : σ.spatial (g ∘ f) = (σ.spatial g).spatial f :=
  ext_label (PBordSimplex.spatial_comp f g _) fun q _ _ =>
    σ.label_congr (Prod.ext rfl (ExtSimplex.map_comp f g q.2))

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (σ : LabelledSimplex a k l) : σ.reindex (fun _ => OrderHom.id) = σ :=
  ext_label (PBordSimplex.reindex_id _) fun _ _ _ => rfl

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {k'' : Fin (e + n) → ℕ}
    (g : ∀ i : Fin (e + n), Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i : Fin (e + n), Fin (k'' i + 1) →o Fin (k' i + 1)) (σ : LabelledSimplex a k l) :
    (σ.reindex g).reindex h = σ.reindex fun i => (g i).comp (h i) :=
  ext_label (PBordSimplex.reindex_comp g h _) fun _ _ _ => rfl

/-- Pulling back commutes with selecting intervals. -/
theorem spatial_reindex (f : Fin (m + 1) → Fin (l + 1))
    (g : ∀ i : Fin (e + n), Fin (k' i + 1) →o Fin (k i + 1)) (σ : LabelledSimplex a k l) :
    (σ.reindex g).spatial f = (σ.spatial f).reindex g :=
  ext_label (PBordSimplex.spatial_reindex f g _) fun _ _ _ => rfl

/-- The labels moved by a family of maps over the Grassmannian, at a parameter that may vary
over the extended simplex. -/
def move (H : C(unitInterval × P, P')) (hH : ∀ u z, a' (H (u, z)) = a z)
    (u : C(ExtSimplex l, unitInterval)) (σ : LabelledSimplex a k l) :
    LabelledSimplex a' k l where
  toPBordSimplex := σ.toPBordSimplex
  isSubmanifold := σ.isSubmanifold
  label := H.comp ((u.comp ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩).prodMk
    σ.label)
  toSubmodule_label q :=
    (congrArg RealGrassmannian.toSubmodule (hH _ _)).trans (σ.toSubmodule_label q)

end LabelledSimplex

/-- The `(e+n)`-uple simplicial space of tangles with labels in `P`. -/
noncomputable def Labelled {P : Type} [TopologicalSpace P]
    (a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))) :
    (Fin (e + n) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => LabelledSimplex a (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (LabelledSimplex.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext σ : 3
        exact LabelledSimplex.spatial_id σ
      map_comp := fun f g => by
        ext σ : 3
        exact LabelledSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom σ }
  map g :=
    { app := fun L => TypeCat.ofHom (LabelledSimplex.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext σ : 3
        exact (LabelledSimplex.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) σ).symm }
  map_id K := by
    ext L σ : 4
    exact LabelledSimplex.reindex_id σ
  map_comp g h := by
    ext L σ : 4
    exact (LabelledSimplex.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) σ).symm

namespace Labelled

variable {P P' P'' : Type} [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace P'']
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {a' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {a'' : C(P'', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}

/-- A map of label spaces over the Grassmannian acts on labelled tangles. -/
noncomputable def map (f : C(P, P')) (hf : ∀ z, a' (f z) = a z) : Labelled a ⟶ Labelled a' where
  app K :=
    { app := fun L => TypeCat.ofHom
        (LabelledSimplex.move (f.comp ContinuousMap.snd) (fun _ => hf) (ContinuousMap.const _ 0))
      naturality := fun L L' φ => by
        ext σ : 3
        exact LabelledSimplex.ext_label rfl fun _ _ _ => rfl }
  naturality K K' g := by
    ext L σ : 4
    exact LabelledSimplex.ext_label rfl fun _ _ _ => rfl

/-- The identity acts as the identity. -/
theorem map_id : map (a := a) (a' := a) (ContinuousMap.id P) (fun _ => rfl) = 𝟙 (Labelled a) := by
  ext K L : 3
  refine ConcreteCategory.hom_ext _ _ fun σ => ?_
  exact LabelledSimplex.ext_label
    (σ := ((map (a := a) (a' := a) (ContinuousMap.id P) fun _ => rfl).app K).app L σ) (τ := σ) rfl
    fun _ _ _ => rfl

/-- The actions of maps over the Grassmannian compose. -/
theorem map_comp_map (f : C(P, P')) (hf : ∀ z, a' (f z) = a z) (g : C(P', P''))
    (hg : ∀ z, a'' (g z) = a' z) :
    map f hf ≫ map g hg = map (g.comp f) fun z => (hg _).trans (hf z) := by
  ext K L : 3
  refine ConcreteCategory.hom_ext _ _ fun σ => ?_
  exact LabelledSimplex.ext_label (σ := ((map f hf ≫ map g hg).app K).app L σ)
    (τ := ((map (g.comp f) fun z => (hg _).trans (hf z)).app K).app L σ) rfl fun _ _ _ => rfl

/-- The parameter on the extended simplex given by a simplex of `Δ[1]`. -/
noncomputable def param {L : SimplexCategoryᵒᵖ} (θ : (Δ[1] : SSet.{0}).obj L) :
    C(ExtSimplex L.unop.len, unitInterval) :=
  ⟨fun s => Set.projIcc (0 : ℝ) 1 zero_le_one
      (ExtSimplex.affine (fun j => (((SSet.stdSimplex.objEquiv θ).toOrderHom j : ℕ) : ℝ)) s),
    continuous_projIcc.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)⟩

/-- The homotopy of a level given by a family of maps over the Grassmannian. -/
noncomputable def homotopyHom (H : C(unitInterval × P, P')) (hH : ∀ u z, a' (H (u, z)) = a z)
    (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    (Labelled a).obj K ⊗ (Δ[1] : SSet.{0}) ⟶ (Labelled a').obj K where
  app L := TypeCat.ofHom fun p => LabelledSimplex.move H hH (param p.2) p.1
  naturality L L' f := by
    ext p : 3
    refine LabelledSimplex.ext_label rfl fun q _ _ => congrArg H (Prod.ext ?_ rfl)
    exact congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one)
      (ExtSimplex.affine_map f.unop.toOrderHom
        (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) q.2).symm

/-- Homotopic maps over the Grassmannian act homotopically on every level. -/
theorem mk_map_app_eq (H : C(unitInterval × P, P')) (hH : ∀ u z, a' (H (u, z)) = a z)
    {f₀ f₁ : C(P, P')} (h₀ : ∀ z, H (0, z) = f₀ z) (h₁ : ∀ z, H (1, z) = f₁ z)
    (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.HomotopyClass.mk
        ((map f₀ (a := a) (a' := a') fun z => by rw [← h₀]; exact hH 0 z).app K) =
      HigherCat.HomotopyClass.mk
        ((map f₁ (a := a) (a' := a') fun z => by rw [← h₁]; exact hH 1 z).app K) := by
  refine HigherCat.HomotopyClass.mk_eq_of_homotopy
    (⟨{ h := homotopyHom H hH K
        h₀ := ?_
        h₁ := ?_
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }⟩ : Nonempty (SSet.Homotopy _ _)).some
  · ext L σ
    refine LabelledSimplex.ext_label rfl fun q hq _ =>
      (congrArg (fun u => H (u, σ.label ⟨q, hq⟩))
        (?_ : param ((SSet.ι₀.app L σ).2 : (Δ[1] : SSet.{0}).obj L) q.2 = 0)).trans (h₀ _)
    change Set.projIcc (0 : ℝ) 1 zero_le_one
      (ExtSimplex.affine (fun _ => ((0 : ℕ) : ℝ)) q.2) = 0
    simp only [Nat.cast_zero, ExtSimplex.affine_zero, Set.projIcc_left]
    rfl
  · ext L σ
    refine LabelledSimplex.ext_label rfl fun q hq _ =>
      (congrArg (fun u => H (u, σ.label ⟨q, hq⟩))
        (?_ : param ((SSet.ι₁.app L σ).2 : (Δ[1] : SSet.{0}).obj L) q.2 = 1)).trans (h₁ _)
    change Set.projIcc (0 : ℝ) 1 zero_le_one
      (ExtSimplex.affine (fun _ => ((1 : ℕ) : ℝ)) q.2) = 1
    simp only [Nat.cast_one, ExtSimplex.affine_one, Set.projIcc_right]
    rfl

/-- A homotopy equivalence over the Grassmannian acts as a weak equivalence on every level. -/
theorem isWeakEquivalence_map_app (f : C(P, P')) (hf : ∀ z, a' (f z) = a z) (g : C(P', P))
    (hg : ∀ z, a (g z) = a' z) (H : C(unitInterval × P, P)) (hH : ∀ u z, a (H (u, z)) = a z)
    (H₀ : ∀ z, H (0, z) = g (f z)) (H₁ : ∀ z, H (1, z) = z) (H' : C(unitInterval × P', P'))
    (hH' : ∀ u z, a' (H' (u, z)) = a' z) (H'₀ : ∀ z, H' (0, z) = f (g z))
    (H'₁ : ∀ z, H' (1, z) = z) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((map f hf).app K) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ ((map g hg).app K) ?_ ?_
  · rw [← NatTrans.comp_app, map_comp_map, ← NatTrans.id_app, ← map_id]
    exact mk_map_app_eq H hH (f₀ := g.comp f) (f₁ := .id P) H₀ H₁ K
  · rw [← NatTrans.comp_app, map_comp_map, ← NatTrans.id_app, ← map_id]
    exact mk_map_app_eq H' hH' (f₀ := f.comp g) (f₁ := .id P') H'₀ H'₁ K

end Labelled

end TangleGeneral.Labels
