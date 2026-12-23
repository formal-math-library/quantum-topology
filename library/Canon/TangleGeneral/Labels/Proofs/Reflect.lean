import Canon.CobordismGeneral.Values.Proofs.Reverse.Index
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.Tangle.Higher.Colimit.TangFamily
import Canon.Lemmas.Tangle.Higher.Moving
import Canon.TangleGeneral.Labels.Proofs.Invariance
import Canon.TangleGeneral.Labels.Proofs.LabelSub
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Labelled tangles reflected in an axis

The change of sign of one coordinate of the boxes carries a family of tangles to one over the
boxes whose intervals in that direction are negated and listed backwards.  Labels follow any map
which carries a normal plane to its reflection, and selected intervals correspond after the
selection in that direction is conjugated by order reversal.

## Main definitions

* `TangleGeneral.Labels.reflectCoord i`: the change of sign of one coordinate.
* `TangleGeneral.Labels.LabelledSimplex.reflect`: a reflected simplex.
* `TangleGeneral.Labels.Labelled.reflect`: the natural map to the tangles read backwards.
* `TangleGeneral.Labels.Labelled.reflectSub`: the same between tangles with labels in sets.
* `TangleGeneral.Labels.pathTransport`: a map of paths of planes.

## Main results

* `TangleGeneral.Labels.LabelledSimplex.reflect_reindex`, `reflect_spatial`: naturality.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open CobordismGeneral.Values (revDirections revMap revMap_self revMap_of_ne)
open scoped Manifold ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

section Coord

variable {ι : Type*} [DecidableEq ι]

/-- The change of sign of one coordinate. -/
def flipCoordinate (i : ι) : (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun j ↦
    if j = i then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ

/-- Its coordinates. -/
@[simp]
theorem flipCoordinate_apply (i : ι) (v : ι → ℝ) (j : ι) :
    flipCoordinate i v j = if j = i then -v j else v j := by
  unfold flipCoordinate
  rw [ContinuousLinearEquiv.piCongrRight_apply]
  split_ifs <;> simp

/-- Changing the sign twice changes nothing. -/
@[simp]
theorem flipCoordinate_flipCoordinate (i : ι) (v : ι → ℝ) :
    flipCoordinate i (flipCoordinate i v) = v :=
  funext fun j ↦ by by_cases h : j = i <;> simp [h]

variable [Fintype ι]

/-- The change of sign of one coordinate, as an isometry. -/
def reflectCoord (i : ι) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toLinearEquiv := ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).trans (flipCoordinate i).toLinearEquiv).trans
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
    change ‖flipCoordinate i v.ofLp j‖ ^ 2 = ‖v j‖ ^ 2
    rw [flipCoordinate_apply]
    split_ifs <;> simp

/-- Its coordinates. -/
@[simp]
theorem reflectCoord_apply (i : ι) (v : EuclideanSpace ℝ ι) (j : ι) :
    reflectCoord i v j = if j = i then -v j else v j :=
  flipCoordinate_apply i v.ofLp j

/-- Changing the sign twice changes nothing. -/
@[simp]
theorem reflectCoord_reflectCoord (i : ι) (v : EuclideanSpace ℝ ι) :
    reflectCoord i (reflectCoord i v) = v :=
  PiLp.ext fun j ↦ by by_cases h : j = i <;> simp [h]

/-- A local equation of a set gives one of the reflected set. -/
theorem isLocalEquation_preimage_reflectCoord (i : ι) {N : Set (EuclideanSpace ℝ ι)}
    {v : EuclideanSpace ℝ ι} {c : ℕ} {F : EuclideanSpace ℝ ι → Fin c → ℝ}
    (hF : IsLocalEquation N (reflectCoord i v) F) :
    IsLocalEquation (reflectCoord i ⁻¹' N) v (F ∘ reflectCoord i) := by
  have hd : fderiv ℝ (reflectCoord i) v =
      (reflectCoord i).toContinuousLinearEquiv.toContinuousLinearMap :=
    (reflectCoord i).toContinuousLinearEquiv.hasFDerivAt.fderiv
  refine hF.comp_contDiff (g := ⇑(reflectCoord i))
    (reflectCoord i).toContinuousLinearEquiv.contDiff fun y ↦ ?_
  obtain ⟨u, rfl⟩ := hF.2.1 y
  exact ⟨reflectCoord i u, congrArg _ (by rw [hd]; exact reflectCoord_reflectCoord i u)⟩

/-- The tangent space of a reflected set is the reflected tangent space. -/
theorem tangentSpace_preimage_reflectCoord (i : ι) {N : Set (EuclideanSpace ℝ ι)}
    {v : EuclideanSpace ℝ ι} (hv : reflectCoord i v ∈ N) {c : ℕ}
    {F : EuclideanSpace ℝ ι → Fin c → ℝ} (hF : IsLocalEquation N (reflectCoord i v) F) :
    tangentSpace (reflectCoord i ⁻¹' N) v =
      (tangentSpace N (reflectCoord i v)).map (reflectCoord i).toLinearEquiv.toLinearMap := by
  have hd : fderiv ℝ (reflectCoord i) v =
      (reflectCoord i).toContinuousLinearEquiv.toContinuousLinearMap :=
    (reflectCoord i).toContinuousLinearEquiv.hasFDerivAt.fderiv
  rw [tangentSpace_preimage_of_transverse (g := reflectCoord i)
    (reflectCoord i).toContinuousLinearEquiv.contDiff hv hF (eq_top_iff.2 fun u _ ↦
      Submodule.mem_sup_left ⟨reflectCoord i u, by rw [hd]; exact reflectCoord_reflectCoord i u⟩),
    hd]
  ext u
  constructor
  · exact fun hu ↦ ⟨reflectCoord i u, hu, reflectCoord_reflectCoord i u⟩
  · rintro ⟨w, hw, rfl⟩
    change reflectCoord i (reflectCoord i w) ∈ tangentSpace N (reflectCoord i v)
    rwa [reflectCoord_reflectCoord]

end Coord

section Windows

variable {d l m : ℕ}

/-- A sequence of intervals negated and listed backwards. -/
def negIntervals {k : ℕ} (I : IntSimplex k l) : IntSimplex k l where
  a j s := -I.b j.rev s
  b j s := -I.a j.rev s
  smooth_a j := by
    obtain ⟨g, hg, e⟩ := I.smooth_b j.rev
    exact ⟨fun x ↦ -g x, hg.neg, fun s ↦ congrArg (- ·) (e s)⟩
  smooth_b j := by
    obtain ⟨g, hg, e⟩ := I.smooth_a j.rev
    exact ⟨fun x ↦ -g x, hg.neg, fun s ↦ congrArg (- ·) (e s)⟩
  lt j s := neg_lt_neg (I.lt j.rev s)
  a_mono _ _ h s := neg_le_neg (I.b_mono _ _ (Fin.rev_le_rev.2 h) s)
  b_mono _ _ h s := neg_le_neg (I.a_mono _ _ (Fin.rev_le_rev.2 h) s)

variable {k : Fin d → ℕ}

/-- A box with the intervals of one direction negated. -/
def reflectWindows (i : Fin d) (I : ∀ j, IntSimplex (k j) l) (j : Fin d) : IntSimplex (k j) l :=
  if j = i then negIntervals (I j) else I j

/-- A point lies in a reflected box when its reflection lies in the box. -/
theorem mem_boxFamily_reflectWindows (i : Fin d) (I : ∀ j, IntSimplex (k j) l)
    (q : (Fin d → ℝ) × ExtSimplex l) :
    q ∈ boxFamily (reflectWindows i I) ↔ (flipCoordinate i q.1, q.2) ∈ boxFamily I := by
  refine forall_congr' fun j ↦ ?_
  by_cases h : j = i <;>
    simp [h, reflectWindows, negIntervals, Fin.rev_last, Fin.rev_zero, neg_lt, lt_neg, and_comm]

/-- Reflected boxes commute with pulling back. -/
theorem spatial_reflectWindows (i : Fin d) (I : ∀ j, IntSimplex (k j) l)
    (f : Fin (m + 1) → Fin (l + 1)) (j : Fin d) :
    (reflectWindows i I j).spatial f = reflectWindows i (fun j ↦ (I j).spatial f) j := by
  unfold reflectWindows
  split_ifs <;> rfl

/-- Selected intervals of reflected boxes are reflected, the selection being conjugated. -/
theorem reindex_reflectWindows {K K' : Fin d → SimplexCategory} (i : Fin d)
    (I : ∀ j, IntSimplex (K j).len l) (g : K' ⟶ K) (j : Fin d) :
    (reflectWindows i I j).reindex (revMap i g j).toOrderHom =
      reflectWindows i (fun j ↦ (I j).reindex (g j).toOrderHom) j := by
  rcases eq_or_ne j i with rfl | h
  · simp only [reflectWindows, if_pos, revMap_self]
    refine IntSimplex.ext (funext fun x ↦ funext fun s ↦ ?_) (funext fun x ↦ funext fun s ↦ ?_)
    · change -(I j).b ((Fin.rev ((g j).toOrderHom x.rev)).rev) s = _
      rw [Fin.rev_rev]
      rfl
    · change -(I j).a ((Fin.rev ((g j).toOrderHom x.rev)).rev) s = _
      rw [Fin.rev_rev]
      rfl
  · rw [revMap_of_ne i g h]
    simp [reflectWindows, h]

end Windows

section Family

variable {r n d l : ℕ} {k : Fin d → ℕ} (i : Fin d)

/-- The reflection of the points of families. -/
def reflectTotal (x : Total r d l) : Total r d l :=
  (x.1, flipCoordinate i x.2.1, x.2.2)

/-- It is continuous. -/
theorem continuous_reflectTotal : Continuous (reflectTotal (r := r) (l := l) i) :=
  continuous_fst.prodMk (((flipCoordinate i).continuous.comp
    (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))

/-- Reflecting twice changes nothing. -/
@[simp]
theorem reflectTotal_reflectTotal (x : Total r d l) : reflectTotal i (reflectTotal i x) = x := by
  simp [reflectTotal]

/-- The reflection of the ambient space. -/
def reflectAmbient (r l : ℕ) : Ambient r d l ≃L[ℝ] Ambient r d l :=
  (ContinuousLinearEquiv.refl ℝ (Fin r → ℝ)).prodCongr
    ((flipCoordinate i).prodCongr (ContinuousLinearEquiv.refl ℝ (Fin (l + 1) → ℝ)))

/-- Reflected families in the ambient space. -/
theorem image_preimage_reflectTotal (M : Set (Total r d l)) :
    Total.toAmbient '' (reflectTotal i ⁻¹' M) =
      reflectAmbient i r l ⁻¹' (Total.toAmbient '' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩
  · rintro ⟨y, hy, hye⟩
    refine ⟨reflectTotal i y, by simpa using hy, ?_⟩
    have h₁ : y.1 = e.1 := congrArg Prod.fst hye
    have h₂ : y.2.1 = flipCoordinate i e.2.1 := congrArg (fun z : Ambient r d l ↦ z.2.1) hye
    have h₃ : y.2.2.1 = e.2.2 := congrArg (fun z : Ambient r d l ↦ z.2.2) hye
    exact Prod.ext h₁ (Prod.ext (by
      change flipCoordinate i y.2.1 = e.2.1
      rw [h₂, flipCoordinate_flipCoordinate]) h₃)

/-- **A reflected family of bordisms.** -/
def reflectBord (σ : PBordSimplex r n d k l) : PBordSimplex r n d k l where
  I := reflectWindows i σ.I
  M := reflectTotal i ⁻¹' σ.M
  subset_box x hx := (mem_boxFamily_reflectWindows i σ.I x.2).2 (σ.subset_box _ hx)
  isBounded := σ.isBounded.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩)
  isClosed x hx hbox := σ.isClosed _
    ((continuous_reflectTotal i).closure_preimage_subset σ.M hx)
    ((mem_boxFamily_reflectWindows i σ.I x.2).1 hbox)
  proper K hK hKc := by
    let u : (Fin d → ℝ) × ExtSimplex l → (Fin d → ℝ) × ExtSimplex l :=
      fun q ↦ (flipCoordinate i q.1, q.2)
    have hu : Continuous u :=
      ((flipCoordinate i).continuous.comp continuous_fst).prodMk continuous_snd
    convert (σ.proper (u '' K) (by
      rintro _ ⟨q, hq, rfl⟩
      exact (mem_boxFamily_reflectWindows i σ.I q).1 (hK hq)) (hKc.image hu)).image
        (continuous_reflectTotal i) using 1
    ext x
    constructor
    · exact fun hx ↦ ⟨reflectTotal i x, ⟨hx.1, _, hx.2, rfl⟩, reflectTotal_reflectTotal i x⟩
    · rintro ⟨y, ⟨hy, q, hq, he⟩, rfl⟩
      refine ⟨by simpa using hy, ?_⟩
      have : (reflectTotal i y).2 = q := by
        change (flipCoordinate i y.2.1, y.2.2) = q
        rw [← he, flipCoordinate_flipCoordinate]
      exact show (reflectTotal i y).2 ∈ K from this ▸ hq
  submersion x hx := by
    rw [image_preimage_reflectTotal]
    exact IsSubmersiveOnAt.preimage_equiv (reflectAmbient i r l) (σ.submersion _ hx)
      (fun w hw ↦ ⟨w, hw, fun _ h ↦ h⟩) fun _ h ↦ h
  cut_submersive j t x hx h₁ h₂ := by
    rw [image_preimage_reflectTotal]
    have h : ∃ t', (σ.I j).a t' x.2.2 ≤ flipCoordinate i x.2.1 j ∧
        flipCoordinate i x.2.1 j ≤ (σ.I j).b t' x.2.2 := by
      rw [flipCoordinate_apply]
      unfold reflectWindows at h₁ h₂
      split_ifs at h₁ h₂ ⊢
      · change -(σ.I j).b t.rev x.2.2 ≤ _ at h₁
        change _ ≤ -(σ.I j).a t.rev x.2.2 at h₂
        exact ⟨t.rev, by linarith, by linarith⟩
      · exact ⟨t, h₁, h₂⟩
    obtain ⟨t', h₁', h₂'⟩ := h
    let L := (LinearEquiv.piCongrRight fun q : {q : Fin d // j ≤ q} ↦
      if q.1 = i then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ).prodCongr
        (LinearEquiv.refl ℝ (Fin (l + 1) → ℝ))
    suffices hp : ∀ e, cutProj r d l j (reflectAmbient i r l e) = L (cutProj r d l j e) from
      IsSubmersiveOnAt.preimage_equiv (reflectAmbient i r l) (σ.cut_submersive j t' _ hx h₁' h₂')
        (fun w hw ↦ ⟨L w, hw, fun v e ↦ L.injective ((hp v).symm.trans e)⟩) fun v h ↦
          ⟨trivial, (congrArg Prod.snd (hp v) ▸ h.2 :)⟩
    refine fun e ↦ Prod.ext (funext fun q ↦ ?_) rfl
    change flipCoordinate i e.2.1 q.1 = (if q.1 = i then LinearEquiv.neg ℝ else
      LinearEquiv.refl ℝ ℝ : ℝ ≃ₗ[ℝ] ℝ) (e.2.1 q.1)
    rw [flipCoordinate_apply]
    split_ifs <;> simp

/-- The members of a reflected family are reflected. -/
theorem fibre_reflectBord (σ : PBordSimplex r n d k l) (s : ExtSimplex l) :
    fibre (reflectBord i σ).M s = reflectCoord (Sum.inr i) ⁻¹' fibre σ.M s := by
  ext v
  change ((fun a ↦ v (Sum.inl a)), flipCoordinate i (fun b ↦ v (Sum.inr b)), s) ∈ σ.M ↔
    ((fun a ↦ reflectCoord (Sum.inr i) v (Sum.inl a)),
      (fun b ↦ reflectCoord (Sum.inr i) v (Sum.inr b)), s) ∈ σ.M
  refine Iff.of_eq (congrArg (· ∈ σ.M) (Prod.ext (funext fun a ↦ ?_) (Prod.ext
    (funext fun b ↦ ?_) rfl)))
  · simp
  · simp

end Family

/-- A map of paths of planes over a map of the points. -/
def pathTransport {G X Y : Type} [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(X, G)} {π' : C(Y, G)} (g : C(G, G)) (f : C(X, Y)) (hf : ∀ x, π' (f x) = g (π x)) :
    C(PathSpace π, PathSpace π') where
  toFun z := ⟨(f z.1.1, g.comp z.1.2), (congrArg g z.2).trans (hf _).symm⟩
  continuous_toFun := ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    ((ContinuousMap.continuous_postcomp g).comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _

variable {r e n : ℕ} (i : Fin (e + n))

/-- The action of the reflection on planes. -/
def reflectPlane : C(RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))),
    RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))) :=
  ⟨RealGrassmannian.mapEquiv (reflectCoord (Sum.inr i)).toContinuousLinearEquiv,
    RealGrassmannian.continuous_mapEquiv _⟩

/-- The plane of a reflected plane. -/
theorem toSubmodule_reflectPlane
    (P : RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))) :
    (reflectPlane i P).toSubmodule =
      P.toSubmodule.map (reflectCoord (Sum.inr i)).toLinearEquiv.toLinearMap :=
  RealGrassmannian.toSubmodule_mapEquiv _ P

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {a' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  (f : C(P, P')) (hf : ∀ z, a' (f z) = reflectPlane i (a z))

namespace LabelledSimplex

/-- The point of a family over a point of the reflected one. -/
def reflectedPoint {k : Fin (e + n) → ℕ} {l : ℕ} (σ : LabelledSimplex a k l) :
    C(points (reflectBord i σ.toPBordSimplex).M, points σ.M) where
  toFun q := ⟨(reflectCoord (Sum.inr i) q.1.1, q.1.2),
    (fibre_reflectBord i σ.toPBordSimplex q.1.2).subset q.2⟩
  continuous_toFun :=
    (((reflectCoord (Sum.inr i)).continuous.comp (continuous_fst.comp
      continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- **A reflected simplex of labelled tangles.** -/
def reflect {k : Fin (e + n) → ℕ} {l : ℕ} (σ : LabelledSimplex a k l) :
    LabelledSimplex a' k l where
  toPBordSimplex := reflectBord i σ.toPBordSimplex
  isSubmanifold s v hv := by
    have e := fibre_reflectBord i σ.toPBordSimplex s
    obtain ⟨F, hF⟩ := σ.isSubmanifold s _ (e.subset hv)
    exact ⟨_, isLocalEquationAt_self_iff.2 (e.symm ▸
      isLocalEquation_preimage_reflectCoord _ (isLocalEquationAt_self_iff.1 hF))⟩
  label := f.comp (σ.label.comp (σ.reflectedPoint i))
  toSubmodule_label q := by
    obtain ⟨F, hF⟩ := σ.isSubmanifold q.1.2 _ (σ.reflectedPoint i q).2
    rw [StableFraming.gaussPlane_self, fibre_reflectBord i σ.toPBordSimplex q.1.2]
    refine Eq.trans ?_ (congrArg Submodule.orthogonal (tangentSpace_preimage_reflectCoord
      (Sum.inr i) (σ.reflectedPoint i q).2 (isLocalEquationAt_self_iff.1 hF)).symm)
    refine Eq.trans ?_ (Submodule.map_orthogonal_equiv _ _)
    refine (congrArg RealGrassmannian.toSubmodule (hf _)).trans ?_
    refine (toSubmodule_reflectPlane i _).trans (congrArg (Submodule.map _) ?_)
    exact (σ.toSubmodule_label (σ.reflectedPoint i q)).trans (StableFraming.gaussPlane_self _ _)

/-- **Reflection commutes with pulling back.** -/
theorem reflect_spatial {k : Fin (e + n) → ℕ} {l m : ℕ} (g : Fin (m + 1) → Fin (l + 1))
    (σ : LabelledSimplex a k l) :
    (σ.spatial g).reflect i f hf = (σ.reflect i f hf).spatial g :=
  ext_label (PBordSimplex.ext (funext fun j ↦ (spatial_reflectWindows i σ.I g j).symm) rfl)
    fun _ _ _ ↦ congrArg f (σ.label_congr rfl)

/-- **Reflection commutes with selecting intervals**, the selection being conjugated. -/
theorem reflect_reindex {K K' : Fin (e + n) → SimplexCategory} {l : ℕ} (g : K' ⟶ K)
    (σ : LabelledSimplex a (fun j ↦ (K j).len) l) :
    (σ.reindex fun j ↦ (g j).toOrderHom).reflect i f hf =
      (σ.reflect i f hf).reindex fun j ↦ (revMap i g j).toOrderHom := by
  refine ext_label (PBordSimplex.ext (funext fun j ↦ (reindex_reflectWindows i σ.I g j).symm)
    (Set.ext fun x ↦ ?_)) fun _ _ _ ↦ congrArg f (σ.label_congr rfl)
  change reflectTotal i x ∈ σ.M ∧
      (reflectTotal i x).2 ∈ boxFamily (fun j ↦ (σ.I j).reindex (g j).toOrderHom) ↔
    reflectTotal i x ∈ σ.M ∧
      x.2 ∈ boxFamily fun j ↦ (reflectWindows i σ.I j).reindex (revMap i g j).toOrderHom
  rw [funext fun j ↦ reindex_reflectWindows i σ.I g j, mem_boxFamily_reflectWindows]
  rfl

end LabelledSimplex

/-- **The reflection of labelled tangles**, into these tangles read backwards in that direction. -/
def Labelled.reflect : Labelled a ⟶ (revDirections i).op ⋙ Labelled a' where
  app K :=
    { app := fun _ ↦ TypeCat.ofHom fun σ ↦ σ.reflect i f hf
      naturality := fun L L' u ↦ by
        ext σ : 3
        exact σ.reflect_spatial i f hf u.unop.toOrderHom }
  naturality K K' g := by
    ext L σ : 4
    exact σ.reflect_reindex i f hf g.unop

/-- **The reflection between tangles with labels in sets.** -/
def Labelled.reflectSub {S : Set P} {T : Set P'} (hST : MapsTo f S T) :
    (labelSub a S).toDiagram ⟶ (revDirections i).op ⋙ (labelSub a' T).toDiagram where
  app K :=
    { app := fun L ↦ ↾fun z ↦ ⟨((Labelled.reflect i f hf).app K).app L z.1, fun _ ↦ hST (z.2 _)⟩
      naturality := fun L L' u ↦ by
        ext z
        refine Subtype.ext ?_
        exact NatTrans.naturality_apply ((Labelled.reflect i f hf).app K) u z.1 }
  naturality K K' g := by
    ext L z
    refine Subtype.ext ?_
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((Labelled.reflect i f hf).naturality g) L) z.1

end TangleGeneral.Labels
