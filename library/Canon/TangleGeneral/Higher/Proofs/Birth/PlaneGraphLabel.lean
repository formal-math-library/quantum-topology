import Canon.TangleGeneral.Continuous.Proofs.Descent
import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraph
import Canon.TangleGeneral.Higher.Proofs.Birth.SheetShear
import Canon.TangleGeneral.Higher.Proofs.NormalPlanes
import Canon.TangleGeneral.Higher.Proofs.ShearFollow
import Canon.TangleGeneral.Higher.Proofs.TurnLoops

/-!
# The labels of graphs over fields of planes

The tangent vectors of a graph over planes lie over the vectors of the planes, and it has one over
each of them.  So its normal planes are shearable to that of any source point whose tangent
vectors without component along a direction lie over the plane, as soon as both move this
coordinate, and a graph with chosen source points follows their labels, the values following the
shears at chosen shares of the parameters.  All data are intrinsic, so the labelled graphs restrict
along maps of vertices and depend on these data alone.

## Main definitions

* `TangleGeneral.Higher.IsSourcePlane`: the planes of source points.
* `TangleGeneral.Higher.planeGraphLabelled`: the graph with the labels of source points.

## Main results

* `TangleGeneral.Higher.apply_normalPlanes_planeGraphBordism_eq_zero_iff`: the tangent vectors.
* `TangleGeneral.Higher.planeGraphLabelled_congr`, `planeGraphLabelled_spatial`: naturality.
-/

open Set Function HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff InnerProductSpace

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {kk kk' : Fin (k + (n + 1)) → ℕ}
  {c c' : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {P P' : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {h h' : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {J J' : ∀ i, IntSimplex (kk i) l}

/-- **The plane of a source point over a plane**: the vertical is not tangent, both planes move
the coordinate left free, and the tangent vectors which do not move it lie over the plane. -/
structure IsSourcePlane (P₀ : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (r : Fin (k + n))
    (Q : Plane k (n + 1)) : Prop where
  /-- The vertical is not tangent. -/
  apply_vertical : Q.1 (verticalVector k n) ≠ 0
  /-- The coordinate is moved. -/
  axis_ne : Q.1 (horizontalVector r) ≠ horizontalVector r
  /-- The plane moves it. -/
  axis_mem : ∃ u, P₀ u = u ∧ u r ≠ 0
  /-- The tangent vectors which do not move it lie over the plane. -/
  over : ∀ t, Q.1 t = 0 → ⟪horizontalVector r, t⟫_ℝ = 0 →
    P₀ (horizontal k n fun i ↦ t (Sum.inr i)) = horizontal k n fun i ↦ t (Sum.inr i)

variable (hP : IsPlaneField P) (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h)
  (hJ : IsPlanePlaced c P h J)

/-- **The tangent vectors of the graph** are those over the vectors of the planes. -/
theorem apply_normalPlanes_planeGraphBordism_eq_zero_iff
    (q : points (planeGraphBordism hP hc hh J hJ).M)
    (t : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) :
    (normalPlanes (planeGraphBordism hP hc hh J hJ) q).1 t = 0 ↔
      ∃ u, P q.1.2.1 u = u ∧ euclidVectorL (k + (n + 1))
        (graphVector h (horizontal k n fun i ↦ q.1.1 (Sum.inr i)) q.1.2.1 u) = t := by
  let x : Total 0 (k + (n + 1)) l :=
    (fun i ↦ q.1.1 (Sum.inl i), fun i ↦ q.1.1 (Sum.inr i), q.1.2)
  obtain ⟨W, dom, φ, coord, hp, hxW, hv⟩ :=
    exists_planePatch hP hc hh J (x := x) (show x ∈ planeGraphSet c P h J from q.2)
  have hxW' : ((0 : Fin 0 → ℝ), fun i ↦ q.1.1 (Sum.inr i), q.1.2.1) ∈ W := by
    convert hxW using 1
    exact Prod.ext (Subsingleton.elim _ _) rfl
  have ht := (hp.fibre_isLocalEquation (s := q.1.2) (x := q.1.1) q.2 hxW').2
  obtain ⟨hτ, hxe⟩ := hp.coord_spec (x := x) q.2 hxW
  obtain ⟨hv₁, hv₂⟩ := hv _ q.1.2 hτ
  rw [← mem_orthogonal_toSubmodule_iff, toSubmodule_normalPlanes, StableFraming.gaussPlane_self,
    Submodule.orthogonal_orthogonal, show fibre (planeGraphBordism hP hc hh J hJ).M q.1.2 =
      fibre (planeGraphSet c P h J) q.1.2 from rfl, ht]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨_, (hv₂ _).2 ⟨v, rfl⟩, ?_⟩
    show euclidVectorL (k + (n + 1)) (graphVector h (horizontal k n x.2.1) q.1.2.1 _) = _
    rw [hxe]
    exact congrArg (euclidVectorL (k + (n + 1))) (hv₁ v).symm
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hev⟩ := (hv₂ u).1 hu
    refine ⟨v, ?_⟩
    show _ = euclidVectorL (k + (n + 1)) (graphVector h (horizontal k n x.2.1) q.1.2.1 u)
    rw [hxe, ← hev]
    exact congrArg (euclidVectorL (k + (n + 1))) (hv₁ v)

/-- **The graph is shearable from a source plane.** -/
theorem IsSourcePlane.isShearable_planeGraphBordism {r : Fin (k + n)} {Q : Plane k (n + 1)}
    (q : points (planeGraphBordism hP hc hh J hJ).M) (hQ : IsSourcePlane (P q.1.2.1) r Q) :
    IsShearable (verticalVector k n) (horizontalVector r) Q
      (normalPlanes (planeGraphBordism hP hc hh J hJ) q) where
  apply_source := hQ.apply_vertical
  apply_target h₀ := by
    obtain ⟨u, -, hu⟩ :=
      (apply_normalPlanes_planeGraphBordism_eq_zero_iff hP hc hh hJ q _).1 h₀
    have hu' := euclidVectorL_injective _ hu
    obtain rfl : u = 0 := by
      rw [← horizontal_graphVector (h := h) (horizontal k n fun i ↦ q.1.1 (Sum.inr i)) q.1.2.1 u,
        hu']
      funext i
      simp [horizontal, lastUnit, Fin.castSucc_ne_last]
    simpa [lastUnit] using congrFun hu' (Fin.last (k + n))
  axis_source := hQ.axis_ne
  axis_target h₀ := by
    obtain ⟨u, hu, hur⟩ := hQ.axis_mem
    let G := normalPlanes (planeGraphBordism hP hc hh J hJ) q
    have hm : horizontalVector r ∈ G.toSubmodule := by
      rw [RealGrassmannian.toSubmodule]
      exact ⟨_, h₀⟩
    have ht : _ ∈ G.toSubmoduleᗮ := (mem_orthogonal_toSubmodule_iff G).2
      ((apply_normalPlanes_planeGraphBordism_eq_zero_iff hP hc hh hJ q _).2 ⟨u, hu, rfl⟩)
    refine hur ?_
    have h₁ := (Submodule.mem_orthogonal _ _).1 ht _ hm
    rw [inner_horizontalVector] at h₁
    exact (congrFun (horizontal_graphVector (h := h) _ q.1.2.1 u) r).symm.trans h₁
  over t ht hft := by
    refine ⟨euclidVectorL (k + (n + 1)) (graphVector h (horizontal k n fun i ↦ q.1.1 (Sum.inr i))
      q.1.2.1 (horizontal k n fun i ↦ t (Sum.inr i))),
      (apply_normalPlanes_planeGraphBordism_eq_zero_iff hP hc hh hJ q _).2
        ⟨_, hQ.over t ht hft, rfl⟩, ?_⟩
    ext (i | i)
    · exact i.elim0
    · simp only [real_inner_comm _ (verticalVector k n), inner_verticalVector]
      induction i using Fin.lastCases with
      | last => simp [verticalVector, lastUnit]
      | cast i =>
        simpa [verticalVector, lastUnit, Fin.castSucc_ne_last, horizontal] using
          congrFun (horizontal_graphVector (h := h) (horizontal k n fun i ↦ q.1.1 (Sum.inr i))
            q.1.2.1 (horizontal k n fun i ↦ t (Sum.inr i))) i

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}

/-- **The graph with the labels of source points**, sheared, and their values following the shears
by an action at the shares `a`. -/
def planeGraphLabelled {r : Fin (k + n)} (α : TwistAction k (n + 1) V)
    (a : C(ExtSimplex l, unitInterval))
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' l)
    (U : C(points (planeGraphBordism hP hc hh J hJ).M, points ρ.M))
    (hU : ∀ q, IsSourcePlane (P q.1.2.1) r (pathStart (markProj π V) (ρ.label (U q)))) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk l :=
  shearFollowed norm_verticalVector (inner_verticalVector_horizontalVector r) α ρ
    (planeGraphBordism hP hc hh J hJ)
    (fun _ _ hx ↦ Continuous.exists_isLocalEquationAt_fibre _ hx) U
    (normalPlanes _) (toSubmodule_normalPlanes _)
    (fun q ↦ (hU q).isShearable_planeGraphBordism hP hc hh hJ q)
    (a.comp ⟨fun q ↦ q.1.2, continuous_snd.comp continuous_subtype_val⟩)

/-- **At the share one** the values are those of the source points. -/
theorem planeGraphLabelled_one {r : Fin (k + n)} (α : TwistAction k (n + 1) V)
    (a : C(ExtSimplex l, unitInterval)) (ha : ∀ s, a s = 1)
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' l)
    (U : C(points (planeGraphBordism hP hc hh J hJ).M, points ρ.M))
    (hU : ∀ q, IsSourcePlane (P q.1.2.1) r (pathStart (markProj π V) (ρ.label (U q)))) :
    planeGraphLabelled hP hc hh hJ α a ρ U hU =
      shearLabelled norm_verticalVector (inner_verticalVector_horizontalVector r) ρ
        (planeGraphBordism hP hc hh J hJ)
        (fun _ _ hx ↦ Continuous.exists_isLocalEquationAt_fibre _ hx) U
        (normalPlanes _) (toSubmodule_normalPlanes _)
        fun q ↦ (hU q).isShearable_planeGraphBordism hP hc hh hJ q :=
  shearFollowed_one _ _ fun _ ↦ ha _

/-- **The graphs depend on the data over the simplex alone.** -/
theorem planeGraphBordism_congr (hP' : IsPlaneField P') (hc' : ContDiff ℝ ∞ c')
    (hh' : ContDiff ℝ ∞ h') (hJ' : IsPlanePlaced c' P' h' J')
    (hcc : ∀ s : ExtSimplex l, c s.1 = c' s.1) (hPP : ∀ s : ExtSimplex l, P s.1 = P' s.1)
    (hhh : ∀ y (s : ExtSimplex l), h (y, s.1) = h' (y, s.1)) (hJJ : J = J') :
    planeGraphBordism hP hc hh J hJ = planeGraphBordism hP' hc' hh' J' hJ' := by
  subst hJJ
  refine PBordSimplex.ext rfl ?_
  show planeGraphSet c P h J = planeGraphSet c' P' h' J
  ext x
  simp only [planeGraphSet, mem_ofPred_eq, hcc, hPP, hhh]

variable {c₁ : (Fin (m + 1) → ℝ) → Fin (k + n) → ℝ}
  {P₁ : (Fin (m + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {h₁ : (Fin (k + n) → ℝ) × (Fin (m + 1) → ℝ) → ℝ} {J₁ : ∀ i, IntSimplex (kk i) m}

/-- **The graphs commute with maps of vertices.** -/
theorem planeGraphBordism_spatial (hP₁ : IsPlaneField P₁) (hc₁ : ContDiff ℝ ∞ c₁)
    (hh₁ : ContDiff ℝ ∞ h₁) (hJ₁ : IsPlanePlaced c₁ P₁ h₁ J₁) (f : Fin (m + 1) → Fin (l + 1))
    (hcc : ∀ s : ExtSimplex m, c₁ s.1 = c (ExtSimplex.map f s).1)
    (hPP : ∀ s : ExtSimplex m, P₁ s.1 = P (ExtSimplex.map f s).1)
    (hhh : ∀ y (s : ExtSimplex m), h₁ (y, s.1) = h (y, (ExtSimplex.map f s).1))
    (hJJ : J₁ = fun i ↦ (J i).spatial f) :
    planeGraphBordism hP₁ hc₁ hh₁ J₁ hJ₁ = (planeGraphBordism hP hc hh J hJ).spatial f := by
  subst hJJ
  refine PBordSimplex.ext rfl ?_
  show planeGraphSet c₁ P₁ h₁ _ = Total.map f ⁻¹' planeGraphSet c P h J
  rw [← planeGraphSet_spatial]
  ext x
  simp only [planeGraphSet, mem_ofPred_eq, hcc, hPP, hhh]
  rfl

/-- The source points chosen at each parameter, as a map of the points of any family. -/
def sectionPoints {d : ℕ} (M : Set (Total 0 d l)) {M' : Set (Total 0 d l)}
    (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin d))) (ho : ∀ s, o s ∈ fibre M' s) :
    C(points M, points M') :=
  ⟨fun q ↦ ⟨(o q.1.2, q.1.2), ho _⟩, ((o.continuous.comp (continuous_snd.comp
    continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

section Labelled

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {r : Fin (k + n)}
  {ρ ρ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' l}
  {o o' : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
  {hP : IsPlaneField P} {hc : ContDiff ℝ ∞ c} {hh : ContDiff ℝ ∞ h}
  {hJ : IsPlanePlaced c P h J} {ho : ∀ s, o s ∈ fibre ρ.M s}
  {hU : ∀ q : points (planeGraphBordism hP hc hh J hJ).M, IsSourcePlane (P q.1.2.1) r
    (pathStart (markProj π V) (ρ.label (sectionPoints _ o ho q)))}
  {α : TwistAction k (n + 1) V} {a a' : C(ExtSimplex l, unitInterval)}

/-- **The labelled graphs depend on the data over the simplex, the source, its points and the
shares.** -/
theorem planeGraphLabelled_congr {hP' : IsPlaneField P'} {hc' : ContDiff ℝ ∞ c'}
    {hh' : ContDiff ℝ ∞ h'} {hJ' : IsPlanePlaced c' P' h' J'} {ho' : ∀ s, o' s ∈ fibre ρ'.M s}
    {hU' : ∀ q : points (planeGraphBordism hP' hc' hh' J' hJ').M, IsSourcePlane (P' q.1.2.1) r
      (pathStart (markProj π V) (ρ'.label (sectionPoints _ o' ho' q)))}
    (hμ : planeGraphBordism hP hc hh J hJ = planeGraphBordism hP' hc' hh' J' hJ') (hρ : ρ = ρ')
    (hoo : o = o') (haa : a = a') :
    planeGraphLabelled hP hc hh hJ α a ρ (sectionPoints _ o ho) hU =
      planeGraphLabelled hP' hc' hh' hJ' α a' ρ' (sectionPoints _ o' ho') hU' := by
  subst hoo hρ haa
  exact shearFollowed_congr (hG := toSubmodule_normalPlanes _)
    (hUG := fun q ↦ (hU q).isShearable_planeGraphBordism hP hc hh hJ q)
    (hG' := toSubmodule_normalPlanes _)
    (hUG' := fun q ↦ (hU' q).isShearable_planeGraphBordism hP' hc' hh' hJ' q) _ _ rfl hμ
    (fun q q' e ↦ congrArg (fun s ↦ (o s, s)) (congrArg Prod.snd e))
    fun q q' e ↦ congrArg a (congrArg Prod.snd e)

/-- **They commute with maps of vertices.** -/
theorem planeGraphLabelled_spatial
    {o₁ : C(ExtSimplex m, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
    {hP₁ : IsPlaneField P₁} {hc₁ : ContDiff ℝ ∞ c₁} {hh₁ : ContDiff ℝ ∞ h₁}
    {hJ₁ : IsPlanePlaced c₁ P₁ h₁ J₁}
    {ρ₁ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' m}
    {ho₁ : ∀ s, o₁ s ∈ fibre ρ₁.M s}
    {hU₁ : ∀ q : points (planeGraphBordism hP₁ hc₁ hh₁ J₁ hJ₁).M, IsSourcePlane (P₁ q.1.2.1) r
      (pathStart (markProj π V) (ρ₁.label (sectionPoints _ o₁ ho₁ q)))}
    (f : Fin (m + 1) → Fin (l + 1))
    (hμ : planeGraphBordism hP₁ hc₁ hh₁ J₁ hJ₁ = (planeGraphBordism hP hc hh J hJ).spatial f)
    (hρ : ρ₁ = ρ.spatial f) (hoo : ∀ s, o₁ s = o (ExtSimplex.map f s))
    {a₁ : C(ExtSimplex m, unitInterval)} (haa : ∀ s, a₁ s = a (ExtSimplex.map f s)) :
    planeGraphLabelled hP₁ hc₁ hh₁ hJ₁ α a₁ ρ₁ (sectionPoints _ o₁ ho₁) hU₁ =
      (planeGraphLabelled hP hc hh hJ α a ρ (sectionPoints _ o ho) hU).spatial f := by
  subst hρ
  let μ := (planeGraphBordism hP hc hh J hJ).spatial f
  have hUG : ∀ q : points μ.M, IsShearable (verticalVector k n) (horizontalVector r)
      (pathStart (markProj π V) ((ρ.spatial f).label (sectionPoints μ.M o₁ ho₁ q)))
      (normalPlanes μ q) := by
    have aux : ∀ ν, planeGraphBordism hP₁ hc₁ hh₁ J₁ hJ₁ = ν → ∀ q : points ν.M,
        IsShearable (verticalVector k n) (horizontalVector r)
          (pathStart (markProj π V) ((ρ.spatial f).label (sectionPoints ν.M o₁ ho₁ q)))
          (normalPlanes ν q) := by
      rintro ν rfl q
      exact (hU₁ q).isShearable_planeGraphBordism hP₁ hc₁ hh₁ hJ₁ q
    exact aux μ hμ
  refine Eq.trans ?_ (shearFollowed_spatial norm_verticalVector
    (inner_verticalVector_horizontalVector r) f (α := α)
    (a := a.comp ⟨fun q ↦ q.1.2, continuous_snd.comp continuous_subtype_val⟩)
    (a' := a₁.comp ⟨fun q : points μ.M ↦ q.1.2, continuous_snd.comp continuous_subtype_val⟩)
    (hμ := fun _ _ hx ↦ Continuous.exists_isLocalEquationAt_fibre _ hx)
    (U := sectionPoints _ o ho) (hG := toSubmodule_normalPlanes _)
    (hUG := fun q ↦ (hU q).isShearable_planeGraphBordism hP hc hh hJ q)
    (hμ' := fun _ _ hx ↦ Continuous.exists_isLocalEquationAt_fibre μ hx)
    (hG' := toSubmodule_normalPlanes μ) (hUG' := hUG) (fun q q' e ↦ ?_)
    fun q q' e ↦ (haa _).trans (congrArg a (congrArg Prod.snd e))).symm
  · exact shearFollowed_congr (hG := toSubmodule_normalPlanes _)
      (hUG := fun q ↦ (hU₁ q).isShearable_planeGraphBordism hP₁ hc₁ hh₁ hJ₁ q)
      (hG' := toSubmodule_normalPlanes _) (hUG' := hUG) _ _ rfl hμ
      (fun q q' e ↦ congrArg (fun s ↦ (o₁ s, s)) (congrArg Prod.snd e))
      fun q q' e ↦ congrArg a₁ (congrArg Prod.snd e)
  · show (o₁ q.1.2, ExtSimplex.map f q.1.2) = (o q'.1.2, q'.1.2)
    rw [hoo, show ExtSimplex.map f q.1.2 = q'.1.2 from congrArg Prod.snd e]

end Labelled

end TangleGeneral.Higher
