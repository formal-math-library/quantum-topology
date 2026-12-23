import Canon.TangleGeneral.Higher.Proofs.Birth.InnerSqueeze
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedCongr
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedStart
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltFamily

/-!
# The tilt as a deformation

Inside the squeezed span of the axis the tilt of a star profile reads the fold and its values
alone.  So the tilted family does not depend on the profile and commutes with maps of vertices, and
tilting the images of a first map deforms any data of a part, starting where the squeeze ends.

## Main definitions

* `TangleGeneral.Higher.foldTiltStage`: the deformation.

## Main results

* `TangleGeneral.IsRisingSpan.spanTiltRate_congr`: the added slope reads the span alone.
* `TangleGeneral.Higher.starTilt_eqOn`: so does the isotopy over the squeezed span.
* `TangleGeneral.Higher.tiltedFamily_spatial`: naturality.
* `TangleGeneral.Higher.toSimplex_foldTiltStage_zero`: the start.
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Generation (AmbientMove positionCoords)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.IsRisingSpan

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {g : ℝ × E → ℝ} {P Q : E → ℝ} {g' : ℝ × E' → ℝ} {P' Q' : E' → ℝ}

/-- **The added slope and the line it adds read the span alone**: functions which agree near it
have the same. -/
theorem spanTiltRate_congr (h : IsRisingSpan g P Q) (h' : IsRisingSpan g' P' Q') {w : E}
    {w' : E'} (hP : P' w' = P w) (hQ : Q' w' = Q w)
    (hev : ∀ X ∈ Icc (P w) (Q w), (fun Y ↦ g' (Y, w')) =ᶠ[𝓝 X] fun Y ↦ g (Y, w)) :
    spanTiltRate g' P' Q' w' = spanTiltRate g P Q w ∧
      ∀ X : ℝ, spanTiltRate g' P' Q' w' * (X - spanInflection g' w') =
        spanTiltRate g P Q w * (X - spanInflection g w) := by
  have hd : ∀ X ∈ Icc (P w) (Q w),
      deriv (fun Y ↦ g' (Y, w')) X = deriv (fun Y ↦ g (Y, w)) X :=
    fun X hX ↦ (hev X hX).deriv_eq
  have hd₂ : ∀ X ∈ Icc (P w) (Q w),
      iteratedDeriv 2 (fun Y ↦ g' (Y, w')) X = iteratedDeriv 2 (fun Y ↦ g (Y, w)) X :=
    fun X hX ↦ ((hev X hX).iteratedDeriv 2).self_of_nhds
  have hl : P w ∈ Icc (P w) (Q w) := left_mem_Icc.2 (h.lt w).le
  have hr : Q w ∈ Icc (P w) (Q w) := right_mem_Icc.2 (h.lt w).le
  by_cases hw : iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧
      0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w)
  · obtain ⟨hc, e⟩ := h.spanInflection_spec hw
    have ec : spanInflection g' w' = spanInflection g w :=
      h'.spanInflection_eq ((hd₂ _ (Ioo_subset_Icc_self hc)).trans e)
    have er : spanTiltRate g' P' Q' w' = spanTiltRate g P Q w := by
      simp only [spanTiltRate, hP, hQ, ec, hd₂ _ hl, hd₂ _ hr, hd _ hl, hd _ hr,
        hd _ (Ioo_subset_Icc_self hc)]
    exact ⟨er, fun X ↦ by rw [er, ec]⟩
  · have e : spanTiltRate g' P' Q' w' = 0 := by
      unfold spanTiltRate
      rw [hP, hQ, if_neg (by rwa [hd₂ _ hl, hd₂ _ hr])]
    have e' : spanTiltRate g P Q w = 0 := if_neg hw
    simp [e, e']

end TangleGeneral.IsRisingSpan

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- **Over the squeezed span the tilt reads the fold alone**: profiles with one fold at two points
with the same intervals tilt there alike. -/
theorem starTilt_eqOn {I₀ : ∀ i, IntSimplex (K i) l} {J₀ : ∀ i, IntSimplex (K i) m}
    (C : StarProfile (lastTwoIntervals I₀)) (C' : StarProfile (lastTwoIntervals J₀))
    (hC : IsSmoothProfile C.profile) (hC' : IsSmoothProfile C'.profile) (hn : 0 < n)
    {T : (Fin (l + 1) → ℝ) → ℝ} {T' : (Fin (m + 1) → ℝ) → ℝ} (hT : ContDiff ℝ ∞ T)
    (hT' : ContDiff ℝ ∞ T') {s : ExtSimplex l} {s' : ExtSimplex m} (hTs : T' s'.1 = T s.1)
    (hset : C'.foldSet s' = C.foldSet s)
    (hprofile : ∀ X ∈ C.foldSet s, C'.profile (X, s') = C.profile (X, s))
    (hgrid : ∀ j, (lastTwoIntervals J₀).lo 1 j s' = (lastTwoIntervals I₀).lo 1 j s ∧
      (lastTwoIntervals J₀).hi 1 j s' = (lastTwoIntervals I₀).hi 1 j s)
    (t : ℝ) {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))}
    (hv : v (Sum.inr (axisDir k n)) ∈ Ioo (C.spanStart s) (C.spanEnd s)) :
    (starTilt C' hC' hn hT').toFun s' t v = (starTilt C hC hn hT).toFun s t v ∧
      (starTilt C' hC' hn hT').invFun s' t v = (starTilt C hC hn hT).invFun s t v := by
  obtain ⟨hP, hQ, hA, hB⟩ : C'.straightStart s' = C.straightStart s ∧
      C'.straightEnd s' = C.straightEnd s ∧ C'.spanStart s' = C.spanStart s ∧
        C'.spanEnd s' = C.spanEnd s :=
    ⟨C.lowerPoint_eq C' hset hprofile hgrid _ _, C.upperPoint_eq C' hset hprofile hgrid _ _,
      C.lowerPoint_eq C' hset hprofile hgrid _ _, C.upperPoint_eq C' hset hprofile hgrid _ _⟩
  have hlt := C.points_lt s
  have hg : ∀ X, profileFunction C (X, s.1) = C.profile (X, s) ∧
      profileFunction C' (X, s'.1) = C'.profile (X, s') := fun X ↦ by
    simp [profileFunction, simplexPoint_val]
  have hval : ∀ X ∈ Icc (C.spanStart s) (C.spanEnd s),
      profileFunction C' (X, s'.1) = profileFunction C (X, s.1) := fun X hX ↦ by
    rw [(hg X).1, (hg X).2, hprofile X (profile_span C hX).1]
  have h := isTiltRoom_starProfile C hC (I₀ (Fin.last (k + n))).smooth_a
    (I₀ (Fin.last (k + n))).smooth_b
  have h' := isTiltRoom_starProfile C' hC' (J₀ (Fin.last (k + n))).smooth_a
    (J₀ (Fin.last (k + n))).smooth_b
  obtain ⟨hrate, hline⟩ := h.toIsRisingSpan.spanTiltRate_congr h'.toIsRisingSpan
    (w := s.1) (w' := s'.1) (by simpa using hP) (by simpa using hQ) fun X hX ↦ by
      rw [pointValue_val, pointValue_val] at hX
      exact eventually_of_mem (Ioo_mem_nhds (hlt.1.trans_le hX.1) (hX.2.trans_lt hlt.2.2))
        fun Y hY ↦ hval Y (Ioo_subset_Icc_self hY)
  have hτ : tiltStage T' (s'.1, t) = tiltStage T (s.1, t) := by simp only [tiltStage, hTs]
  have ha : tiltFactor (profileFunction C') (pointValue C'.straightStart)
      (pointValue C'.straightEnd) (pointValue C'.spanStart) (pointValue C'.spanEnd)
      (pointValue ((lastTwoIntervals J₀).lo 1 0))
      (pointValue ((lastTwoIntervals J₀).hi 1 (Fin.last _))) T' (s'.1, t) =
      tiltFactor (profileFunction C) (pointValue C.straightStart)
      (pointValue C.straightEnd) (pointValue C.spanStart) (pointValue C.spanEnd)
      (pointValue ((lastTwoIntervals I₀).lo 1 0))
      (pointValue ((lastTwoIntervals I₀).hi 1 (Fin.last _))) T (s.1, t) := by
    simp only [tiltFactor, tiltFlattening, hτ, hrate, pointValue_val, hA, hB,
      (hgrid 0).1, (hgrid (Fin.last _)).2,
      hval _ (left_mem_Icc.2 (hlt.1.trans (hlt.2.1.trans hlt.2.2)).le),
      hval _ (right_mem_Icc.2 (hlt.1.trans (hlt.2.1.trans hlt.2.2)).le)]
  set y := (positionCoords 0 (k + (n + 1)) v).2 with hy
  have hyX : y (axisDir k n) = v (Sum.inr (axisDir k n)) := rfl
  have hrise : tiltRise (axisDir k n) (profileFunction C') (pointValue C'.straightStart)
      (pointValue C'.straightEnd) T' (y, (s'.1, t)) =
      tiltRise (axisDir k n) (profileFunction C) (pointValue C.straightStart)
        (pointValue C.straightEnd) T (y, (s.1, t)) := by
    simp only [tiltRise, hτ, hline]
  have hgy := hval _ (hyX ▸ Ioo_subset_Icc_self hv)
  have hne := axisDir_ne_last (k := k) hn
  constructor <;>
    refine congrArg (fun z ↦ (positionCoords 0 (k + (n + 1))).symm (0, z)) ?_
  · simp only [untiltCoords, unflattenMove, ← hy, hrise, ha, Pi.sub_apply,
      Pi.single_eq_of_ne hne, sub_zero, hgy]
  · simp only [tiltCoords, flattenMove, ← hy, hrise, ha, hgy]

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l)
  (C : FoldStar σ.toPBordSimplex) (hn : 0 < n) (hs : HasFoldSlopes σ.toPBordSimplex C.toProfile)
  (α : TwistAction k (n + 1) V) (w : Fin (l + 1) → ℝ)

/-- An isotopy pulling back into the squeezed boxes as the tilt does over their span gives the
tilted family. -/
theorem moveLabelled_eq_tiltedFamily (φ : AmbientMove 0 (k + (n + 1)) l)
    (J : ∀ i, IntSimplex (K i) l)
    (hJ : J = foldIntervals C.toProfile C.isSmooth fun _ ↦ 1)
    (hbox : ∀ x : Total 0 (k + (n + 1)) l, x.2 ∈ boxFamily J →
      (φ.pullback x).2 ∈ boxFamily σ.toPBordSimplex.I)
    (hcut : φ.IsCutInto σ.toPBordSimplex J)
    (heq : ∀ s t v, v (Sum.inr (axisDir k n)) ∈
        Ioo (C.toProfile.spanStart s) (C.toProfile.spanEnd s) →
      (starTilt C.toProfile C.isSmooth hn (contDiff_tiltTimes w)).toFun s t v = φ.toFun s t v ∧
      (starTilt C.toProfile C.isSmooth hn (contDiff_tiltTimes w)).invFun s t v =
        φ.invFun s t v) :
    φ.moveLabelled σ J hbox hcut (φ.followValue α) = tiltedFamily σ C hn hs α w := by
  subst hJ
  refine (AmbientMove.moveLabelled_congr_of_eqOn α _ _ _ _
    (fun s ↦ {v | v (Sum.inr (axisDir k n)) ∈
      Ioo (C.toProfile.spanStart s) (C.toProfile.spanEnd s)})
    (fun s ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ _)) (fun s v hv ↦ ?_)
    (fun s t v hv ↦ ?_) fun s t v hv ↦ heq s t v hv).symm
  · obtain ⟨e, e'⟩ := foldIntervals_one_span C.toProfile C.isSmooth hn s
    exact ⟨e ▸ (hv (axisDir k n)).1, e' ▸ (hv (axisDir k n)).2⟩
  · show untiltCoords (axisDir k n) (Fin.last (k + n)) _ _ _ _ _ _ _ _
      ((positionCoords 0 (k + (n + 1)) v).2, (s.1, t)) (axisDir k n) ∈
        Ioo (C.toProfile.spanStart s) (C.toProfile.spanEnd s)
    simp only [untiltCoords, unflattenMove, Function.update_of_ne (axisDir_ne_last hn),
      Pi.sub_apply, Pi.single_eq_of_ne (axisDir_ne_last hn), sub_zero]
    exact hv

/-- **The tilted family depends on the family alone.** -/
theorem tiltedFamily_congr
    {σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l}
    (hσ : σ = σ') (C' : FoldStar σ'.toPBordSimplex)
    (hs' : HasFoldSlopes σ'.toPBordSimplex C'.toProfile) :
    tiltedFamily σ' C' hn hs' α w = tiltedFamily σ C hn hs α w := by
  subst hσ
  refine moveLabelled_eq_tiltedFamily σ C hn hs α w _ _ ?_ _ _ fun s t v hv ↦ ?_
  · refine (foldIntervals_eq C.toProfile C.isSmooth (fun _ ↦ 1) hn C'.toProfile C'.isSmooth id
      (funext fun i ↦ ?_) (fun t ↦ ?_) fun t ↦ ?_).trans (funext fun i ↦ ?_)
    · ext <;> simp [IntSimplex.spatial, ExtSimplex.map_id]
    · rw [ExtSimplex.map_id]; exact (C.fold_eq C' t).1
    · rw [ExtSimplex.map_id]; exact (C.fold_eq C' t).2
    · ext <;> simp [IntSimplex.spatial, ExtSimplex.map_id]
  · obtain ⟨hset, hprofile⟩ := C.fold_eq C' s
    have := starTilt_eqOn C.toProfile C'.toProfile C.isSmooth C'.isSmooth hn
      (contDiff_tiltTimes w) (contDiff_tiltTimes w) (s := s) (s' := s) rfl hset hprofile
      (fun _ ↦ ⟨rfl, rfl⟩) t hv
    exact ⟨this.1.symm, this.2.symm⟩

/-- **The tilt commutes with maps of vertices**, for any profile of the pulled back family. -/
theorem tiltedFamily_spatial (f : Fin (m + 1) → Fin (l + 1))
    (C' : FoldStar (σ.spatial f).toPBordSimplex)
    (hs' : HasFoldSlopes (σ.spatial f).toPBordSimplex C'.toProfile) :
    (tiltedFamily σ C hn hs α w).spatial f = tiltedFamily (σ.spatial f) C' hn hs' α (w ∘ f) := by
  have hfold := fun t ↦ (C.spatial f).fold_eq C' t
  refine (AmbientMove.moveLabelled_spatial _ σ _ _ _ _ f (AmbientMove.IsCutInto.spatial
    (pullback_starTilt_mem C.toProfile C.isSmooth hn (contDiff_tiltTimes w))
    (isCutInto_starTilt hn (contDiff_tiltTimes w) σ.toPBordSimplex C.toProfile C.isFold hs
      C.isSmooth) f)).trans
    (moveLabelled_eq_tiltedFamily (σ.spatial f) C' hn hs' α (w ∘ f) _ _ ?_ _ _ fun s t v hv ↦ ?_)
  · exact (foldIntervals_eq C.toProfile C.isSmooth (fun _ ↦ 1) hn C'.toProfile C'.isSmooth f rfl
      (fun t ↦ (hfold t).1) fun t ↦ (hfold t).2).symm
  · refine starTilt_eqOn C.toProfile C'.toProfile C.isSmooth C'.isSmooth hn
      (contDiff_tiltTimes w) (contDiff_tiltTimes (w ∘ f)) (s := ExtSimplex.map f s) (s' := s) ?_
      (hfold s).1 (hfold s).2 (fun _ ↦ ⟨rfl, rfl⟩) t ?_
    · rw [tiltTimes_val, tiltTimes_val, ExtSimplex.affine_map]
    · have e := C.toProfile.lowerPoint_eq (θ := 1 / 6) C'.toProfile (hfold s).1 (hfold s).2
        (fun _ ↦ ⟨rfl, rfl⟩) (by norm_num) (by norm_num)
      have e' := C.toProfile.upperPoint_eq (θ := 1 / 6) C'.toProfile (hfold s).1 (hfold s).2
        (fun _ ↦ ⟨rfl, rfl⟩) (by norm_num) (by norm_num)
      exact ⟨e ▸ hv.1, e' ▸ hv.2⟩

/-- **With the times zero nothing moves**: the tilted family is the squeezed one. -/
theorem tiltedFamily_zero :
    tiltedFamily σ C hn hs α (fun _ ↦ 0) =
      squeezeFold σ C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1 := by
  set φ := starTilt C.toProfile C.isSmooth hn (contDiff_tiltTimes fun _ : Fin (l + 1) ↦ (0 : ℝ))
  have h : ∀ s t v, φ.toFun s t v = v := fun s t v ↦
    (positionCoords 0 (k + (n + 1))).injective (Prod.ext (Subsingleton.elim _ _) (by
      simp [φ, starTilt, IsTiltRoom.tiltAmbient, AmbientMove.ofCoordinates, untiltCoords,
        unflattenMove, tiltRise, tiltFactor, tiltStage, tiltTimes, Real.smoothTransition.zero]))
  have hpull : ∀ x : Total 0 (k + (n + 1)) l, φ.pullback x = x := fun x ↦ by
    simp [AmbientMove.pullback, h]
  refine LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun x ↦ ?_)) fun q hq _ ↦ ?_
  · show φ.pullback x ∈ σ.M ∧ x.2 ∈ boxFamily _ ↔ _
    rw [hpull]
    exact (mem_squeezeFold_iff σ C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1).symm
  · exact (φ.label_moveLabelled_of_forall_eq h σ _ _ _ α ⟨q, hq⟩).trans
      (σ.label_congr (Prod.ext (h _ _ _) rfl))

section Stage

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (hfold : ∀ {L} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hslopes : ∀ {L} (z : (Z : SSet).obj L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))),
      HasFoldSlopes (LabelledSimplex.toPBordSimplex (r.app L z)) C.toProfile)
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))),
      tiltedFamily (r.app L z : LabelledSimplex (r := 0) (e := k) (n := n + 1)
        (pathStart (markProj π V)) _ _) C hn (hslopes z C) α w ∈ Z.obj L)

/-- The tilted image of a family, by some profile. -/
def tiltedImage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) :
    (Z : SSet).obj L :=
  ⟨_, hmem w z (hfold z).some⟩

/-- **The tilt after the first map**, as a deformation of any data of the part. -/
def foldTiltStage : S.Stage where
  deform w D := S.choose (tiltedImage hn α r hfold hslopes hmem w (S.toSimplex D))
  congr := fun {L} w {D D'} h ↦ by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    exact Subtype.ext (tiltedFamily_congr _ _ hn (hslopes _ _) α w
      (congrArg (fun z ↦ r.app L z) h.symm) _ (hslopes _ _))
  natural := fun {L L'} f w D ↦ by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    have key : ∀ σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
        (fun i ↦ (d.unop i).len) L'.unop.len,
        (r.app L (S.toSimplex D) : LabelledSimplex (r := 0) (e := k) (n := n + 1)
          (pathStart (markProj π V)) _ _).spatial f.unop.toOrderHom = σ' →
        ∀ (C' : FoldStar σ'.toPBordSimplex) (hs' : HasFoldSlopes σ'.toPBordSimplex C'.toProfile),
          (tiltedFamily (r.app L (S.toSimplex D) : LabelledSimplex (r := 0) (e := k) (n := n + 1)
            (pathStart (markProj π V)) _ _) (hfold _).some hn (hslopes _ _) α w).spatial
              f.unop.toOrderHom = tiltedFamily σ' C' hn hs' α (w ∘ f.unop.toOrderHom) := by
      rintro _ rfl C' hs'
      exact tiltedFamily_spatial _ _ hn _ α w _ C' hs'
    refine Subtype.ext (key _ ?_ _ (hslopes _ _)).symm
    rw [S.toSimplex_comap]
    exact (ConcreteCategory.congr_hom (r.naturality f) (S.toSimplex D)).symm

/-- **Its values are the tilted images.** -/
theorem toSimplex_foldTiltStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) (C : FoldStar (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex D)))) :
    (S.toSimplex ((foldTiltStage hn α S r hfold hslopes hmem).deform w D)).1 =
      tiltedFamily (r.app L (S.toSimplex D) : LabelledSimplex (r := 0) (e := k) (n := n + 1)
        (pathStart (markProj π V)) _ _) C hn (hslopes _ C) α w :=
  (congrArg Subtype.val (S.toSimplex_choose _)).trans
    (tiltedFamily_congr _ C hn (hslopes _ C) α w rfl _ (hslopes _ _))

/-- **It starts where the squeeze ends.** -/
theorem toSimplex_foldTiltStage_zero
    (hsq : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L)
      (C : FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))),
        squeezeFold (r.app L z : LabelledSimplex (r := 0) (e := k) (n := n + 1)
          (pathStart (markProj π V)) _ _) C.toProfile C.isFold C.isSmooth hn w ∈ Z.obj L)
    {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    S.toSimplex ((foldSqueezeStage S r hfold hn hsq).deform (fun _ ↦ 1) D) =
      S.toSimplex ((foldTiltStage hn α S r hfold hslopes hmem).deform (fun _ ↦ 0) D) := by
  obtain ⟨C⟩ := hfold (S.toSimplex D)
  exact Subtype.ext ((toSimplex_foldSqueezeStage S r hfold hn hsq (fun _ ↦ 1) D C).trans
    ((tiltedFamily_zero _ C hn (hslopes _ C) α).symm.trans
      (toSimplex_foldTiltStage hn α S r hfold hslopes hmem (fun _ ↦ 0) D C).symm))

end Stage

end TangleGeneral.Higher
