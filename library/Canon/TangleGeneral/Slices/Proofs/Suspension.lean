import Canon.Tangle.Higher.Point
import Canon.Lemmas.Tangle.Higher.Stabilize
import Canon.TangleGeneral.Labels.Proofs.Labelled
import Canon.TangleGeneral.Slices.Proofs.Planes
import Canon.TangleGeneral.Slices.Proofs.TimeProduct

/-!
# Products of labelled tangles with a new last time

Let the labels of a tangle carry paths of planes in one more coordinate, from the normal plane
included with vanishing last time to the base plane.  The product of a labelled tangle with an
interval is then a framed tangle without critical point of the new time, framed by the paths of
the labels.  With the interval from `-3` to `-1` this is natural in all structure maps, and the
point with a label of constant path goes to the framed point.

## Main definitions

* `TangleGeneral.Slices.inclTime r d`: the inclusion with vanishing last time.
* `TangleGeneral.Slices.suspLabelledSimplex`: the product, with any intervals in the new direction.
* `TangleGeneral.Slices.suspLabelled`: the map of multi-simplicial spaces.

## Main results

* `TangleGeneral.Slices.isSubmersiveOnAt_suspLabelledSimplex`: the new time is regular.
* `TangleGeneral.Slices.suspLabelledSimplex_point`: the point goes to the framed point.
-/

open CategoryTheory Simplicial Opposite ContinuousLinearMap HigherBord HigherTangle

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Slices

variable {r e n d l m : ℕ}

/-- The inclusion of `ℝ^r × ℝ^d` in `ℝ^r × ℝ^(d+1)` as the vectors with vanishing last time. -/
def inclTime (r d : ℕ) :
    EuclideanSpace ℝ (Fin r ⊕ Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) where
  toFun v := WithLp.toLp 2
    (Sum.elim (fun i => v (Sum.inl i)) (Fin.snoc (fun j => v (Sum.inr j)) 0))
  map_add' a b := by
    ext i
    rcases i with i | j
    · simp
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  map_smul' c a := by
    ext i
    rcases i with i | j
    · simp
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
    simp

/-- Forgetting the last time. -/
def dropTime (w : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))) : EuclideanSpace ℝ (Fin r ⊕ Fin d) :=
  WithLp.toLp 2 (Sum.elim (fun i => w (Sum.inl i)) fun j => w (Sum.inr j.castSucc))

/-- The adjoint of the inclusion forgets the last time. -/
theorem adjoint_inclTime (w : EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1))) :
    adjoint (inclTime r d).toContinuousLinearMap w = dropTime w := by
  refine ext_inner_left ℝ fun z => ?_
  rw [adjoint_inner_right]
  change inner ℝ (inclTime r d z) w = _
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
  simp [inclTime, dropTime]

section Fibre

variable {K : Fin (d + 1) → ℕ}

/-- A fibre of a product with a new time: the cylinder over the fibre, cut to the box. -/
theorem fibre_timeProduct_M (σ : PBordSimplex r n d (fun i => K i.castSucc) l)
    (J : IntSimplex (K (Fin.last d)) l) (s : ExtSimplex l) :
    fibre (timeProduct σ J).M s =
      adjoint (inclTime r d).toContinuousLinearMap ⁻¹' fibre σ.M s ∩
        {v | (fun j => v (Sum.inr j), s) ∈ boxFamily (timeProduct σ J).I} := by
  ext v
  rw [Set.mem_inter_iff, Set.mem_preimage, adjoint_inclTime]
  rfl

end Fibre

/-- The interval of the framed point, repeated. -/
def pointTime (k l : ℕ) : IntSimplex k l :=
  IntSimplex.constFamily k l (-3) (-1) (by norm_num)

/-- A multi-index without its last place. -/
abbrev forgetTime (e n : ℕ) :
    (Fin (e + (n + 1)) → SimplexCategory)ᵒᵖ ⥤ (Fin (e + n) → SimplexCategory)ᵒᵖ :=
  (HigherCat.initFunctor (e + n)).op

variable {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  (γ : C(P × unitInterval,
    RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + (n + 1))))))
  (h₀ : ∀ z, γ (z, 0) = includePlane (inclTime r (e + n)) (a z))
  (h₁ : ∀ z, (γ (z, 1)).toSubmodule = basePlane r e (n + 1))

section Simplex

variable {K K' : Fin (e + n + 1) → ℕ} (σ : Labels.LabelledSimplex a (fun i => K i.castSucc) l)
  (J : IntSimplex (K (Fin.last (e + n))) l)

include σ in
/-- A fibre of the product has local equations: those of the fibre, read without the last time. -/
theorem exists_isLocalEquation_timeProduct (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n + 1)))
    (hv : v ∈ fibre (timeProduct σ.toPBordSimplex J).M s) :
    ∃ F : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n + 1)) → Fin (r + e) → ℝ,
      IsLocalEquation (fibre (timeProduct σ.toPBordSimplex J).M s) v F := by
  rw [fibre_timeProduct_M] at hv ⊢
  obtain ⟨G, hG⟩ := σ.isSubmanifold s _ hv.1
  refine ⟨_, ((isLocalEquationAt_self_iff.1 hG).comp_linear
    (adjoint (inclTime r (e + n)).toContinuousLinearMap) fun y => ?_).inter_open
    (isOpen_setOf_mem_boxFamily r _ s) hv.2⟩
  obtain ⟨w, hw⟩ := (isLocalEquationAt_self_iff.1 hG).2.1 y
  exact ⟨inclTime r (e + n) w, by rw [StarProjection.adjoint_linearIsometry_apply]; exact hw⟩

/-- The normal plane of the product at a point is the included label's plane. -/
theorem orthogonal_tangentSpace_timeProduct (q : Labels.points (timeProduct σ.toPBordSimplex J).M)
    (hq : (adjoint (inclTime r (e + n)).toContinuousLinearMap q.1.1, q.1.2) ∈
      {p : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l | p.1 ∈ fibre σ.M p.2}) :
    (includePlane (inclTime r (e + n)) (a (σ.label ⟨_, hq⟩))).toSubmodule =
      (tangentSpace (fibre (timeProduct σ.toPBordSimplex J).M q.1.2) q.1.1)ᗮ := by
  obtain ⟨⟨v, s⟩, hv⟩ := q
  change v ∈ fibre (timeProduct σ.toPBordSimplex J).M s at hv
  obtain ⟨G, hG⟩ := σ.isSubmanifold s _ hq
  have hG' := isLocalEquationAt_self_iff.1 hG
  have ht := tangentSpace_preimage_linear (N := fibre σ.M s)
    (adjoint (inclTime r (e + n)).toContinuousLinearMap) hq hG' fun y => by
    obtain ⟨w, hw⟩ := hG'.2.1 y
    exact ⟨inclTime r (e + n) w, by rw [StarProjection.adjoint_linearIsometry_apply]; exact hw⟩
  rw [fibre_timeProduct_M] at hv ⊢
  rw [tangentSpace_inter_of_isOpen (isOpen_setOf_mem_boxFamily r _ s) hv.2, ht,
    orthogonal_comap_adjoint]
  change (_ ∘L _ ∘L _).range = _
  rw [StarProjection.range_map]
  exact congrArg (Submodule.map (inclTime r (e + n)).toLinearMap)
    ((σ.toSubmodule_label ⟨_, hq⟩).trans (StableFraming.gaussPlane_self _ _))

/-- The point of the old family under a point of the product. -/
def dropPoint : C(Labels.points (timeProduct σ.toPBordSimplex J).M, Labels.points σ.M) :=
  ⟨fun q => ⟨(adjoint (inclTime r (e + n)).toContinuousLinearMap q.1.1, q.1.2),
      ((fibre_timeProduct_M σ.toPBordSimplex J q.1.2).subset q.2).1⟩,
    (((adjoint (inclTime r (e + n)).toContinuousLinearMap).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

/-- **The product of a labelled simplex with intervals in a new last time, framed by the paths of
its labels.** -/
def suspLabelledSimplex : TangSimplex r e (n + 1) K l where
  toPBordSimplex := timeProduct σ.toPBordSimplex J
  framing s := Framing.ofEuclidean
    (fun v hv => exists_isLocalEquation_timeProduct σ J s v hv)
    (fun x t => γ (σ.label (dropPoint σ J ⟨(x.1, s), x.2⟩), t))
    (γ.continuous.comp ((σ.label.continuous.comp ((dropPoint σ J).continuous.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).subtype_mk
        fun p => p.1.2))).prodMk continuous_snd))
    (fun x => (congrArg RealGrassmannian.toSubmodule (h₀ _)).trans
      (orthogonal_tangentSpace_timeProduct σ J ⟨(x.1, s), x.2⟩ _))
    fun _ => h₁ _
  continuous_framing := γ.continuous.comp
    ((σ.label.continuous.comp ((dropPoint σ J).continuous.comp continuous_fst)).prodMk
      continuous_snd)

/-- The product has no critical point of the new time. -/
theorem isSubmersiveOnAt_suspLabelledSimplex {x : Total r (e + n + 1) l}
    (hx : x ∈ (suspLabelledSimplex γ h₀ h₁ σ J).M) :
    IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' (suspLabelledSimplex γ h₀ h₁ σ J).M)
      (cutProj r (e + n + 1) l (Fin.last (e + n))) (Submodule.prod ⊤ (simplexDirection l))
      x.toAmbient :=
  isSubmersiveOnAt_timeSet_last σ.toPBordSimplex J hx

/-- Products commute with selecting intervals. -/
theorem suspLabelledSimplex_reindex
    (g : ∀ i : Fin (e + n + 1), Fin (K' i + 1) →o Fin (K i + 1)) :
    TangSimplex.reindex (e := e) (n := n + 1) g (suspLabelledSimplex γ h₀ h₁ σ J) =
      suspLabelledSimplex γ h₀ h₁ (σ.reindex fun i => g i.castSucc)
        (J.reindex (g (Fin.last (e + n)))) :=
  TangSimplex.ext_framing (timeProduct_reindex σ.toPBordSimplex J g) fun _ _ _ _ _ => rfl

/-- Products commute with maps of parameters. -/
theorem suspLabelledSimplex_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    TangSimplex.spatial (e := e) (n := n + 1) f (suspLabelledSimplex γ h₀ h₁ σ J) =
      suspLabelledSimplex γ h₀ h₁ (σ.spatial f) (J.spatial f) :=
  TangSimplex.ext_framing (timeProduct_spatial σ.toPBordSimplex J f) fun _ _ _ _ _ => rfl

end Simplex

/-- **Products of labelled tangles with the interval of the framed point, as a map of
multi-simplicial spaces.** -/
def suspLabelled : forgetTime e n ⋙ Labels.Labelled a ⟶ Tang r e (n + 1) where
  app _ :=
    { app := fun _ => TypeCat.ofHom fun σ => suspLabelledSimplex γ h₀ h₁ σ (pointTime _ _)
      naturality := fun L L' f => by
        ext σ : 3
        exact (suspLabelledSimplex_spatial (r := r) (e := e) (n := n) γ h₀ h₁ _ (pointTime _ _)
          f.unop.toOrderHom).symm }
  naturality K K' g := by
    ext L σ : 4
    exact (suspLabelledSimplex_reindex (r := r) (e := e) (n := n) γ h₀ h₁ _ (pointTime _ _)
      fun i => (g.unop i).toOrderHom).symm

/-- The interval of the framed point at index zero is the standard one. -/
theorem standardIntervals_zero_eq (l : ℕ) : standardIntervals 0 l = pointTime 0 l := by
  refine IntSimplex.ext ?_ ?_ <;>
  · funext j s
    simp [standardIntervals, pointTime, IntSimplex.constFamily, Fin.fin_one_eq_zero j]

include γ h₀ h₁ in
/-- **The product of the point with a label of constant path is the framed point.** -/
theorem suspLabelledSimplex_point {K : Fin (e + n + 1) → ℕ}
    (hK : K (Fin.last (e + n)) = 0) (σ : Labels.LabelledSimplex a (fun i => K i.castSucc) l)
    (hσ : σ.toPBordSimplex = (TangSimplex.point r e n (fun i => K i.castSucc) l).toPBordSimplex)
    (hγ : ∀ q t, γ (σ.label q, t) = basePoint r e (n + 1)) :
    suspLabelledSimplex γ h₀ h₁ σ (pointTime _ l) = TangSimplex.point r e (n + 1) K l := by
  have hJ : standardIntervals (K (Fin.last (e + n))) l = pointTime _ l := by
    rw [hK]
    exact standardIntervals_zero_eq l
  have hI : IntSimplex.snocFamily (fun i => standardIntervals (K i.castSucc) l)
      (pointTime (K (Fin.last (e + n))) l) = fun i => standardIntervals (K i) l := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [hJ]
    · simp
  refine TangSimplex.ext_framing ?_ fun s v hv hv' t => hγ _ t
  change timeProduct σ.toPBordSimplex (pointTime _ l) = _
  rw [hσ]
  refine PBordSimplex.ext hI (Set.ext fun x => ?_)
  change (_ ∧ _ ∧ x.initBox.2 ∈ boxFamily fun i => standardIntervals (K i.castSucc) l) ∧
      x.2 ∈ boxFamily (IntSimplex.snocFamily (fun i => standardIntervals (K i.castSucc) l) _) ↔
    _ ∧ _ ∧ x.2 ∈ boxFamily fun i => standardIntervals (K i) l
  rw [hI]
  constructor
  · rintro ⟨⟨h₁', h₂', -⟩, h₃⟩
    exact ⟨h₁', h₂', h₃⟩
  · rintro ⟨h₁', h₂', h₃⟩
    exact ⟨⟨h₁', h₂', fun i => h₃ i.castSucc⟩, h₃⟩

end TangleGeneral.Slices
