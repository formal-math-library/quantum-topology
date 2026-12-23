/-
Pictures of planar surfaces with holes about slots, and the maps of the plane which draw 2-cells.
-/
import Canon.Lemmas.BordismPresentation.Model.AxialRigidity
import Canon.Lemmas.BordismPresentation.Model.CircleReflection
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotPlane

/-!
# Pictures of planar surfaces

A planar surface onto the circle has pictures at all small scales `δ`: axial models whose holes lie
about the multiples of `δ`.  A 2-cell between two such surfaces is drawn by a map `G` of the plane
if it is the class of an isomorphism which is `G` in the pictures, in the coordinate in which the
slots are the integers.  A 2-cell which commutes with the reflections is drawn by the identity.

## Main definitions

* `PlanarBook.IsPicture f slot dir τ δ κ`: the pictures.
* `PlanarBook.Slotted f`: the slots of the incoming circles of the surface `f`.
* `PlanarBook.Draws s t η G`: the map `G` draws the 2-cell `η`.

## Main results

* `PlanarBook.draws_of_isReflectedCell`: reflected cells are drawn by the identity.
* `PlanarBook.Draws.of_eventually`: one pair of pictures for each scale is enough.
* `PlanarBook.Draws.comp`, `PlanarBook.Draws.inv`: composites and inverses.
-/

open Set Filter Function CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model
open Manifold (halfLineMk halfLineCoord halfLineCoord_nonneg)
open PlanarDomain
open scoped ContDiff Topology Manifold ComplexConjugate CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.PlanarBook

section Plane

variable {M : ClosedOrientedManifold 1} {W : BordismB M circle} {ι : W.carrier → ℂ}
  {cen cen' : M.carrier → ℂ} {dir : M.carrier → Circle} {r s k R : ℝ}

/-- A similarity near the points of a disc carries it to a disc. -/
theorem image_ball_of_similarity {F : ℂ → ℂ} {c c' : ℂ} (hs : r < s) (hk : 0 < k)
    (hF : ∀ z, ‖z - c‖ ≤ s → F z = c' + k • (z - c)) :
    F '' Metric.ball c r = Metric.ball c' (k * r) := by
  ext z
  simp only [mem_image, mem_ball_iff_norm]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hF w (hw.le.trans hs.le), add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hk.le]
    exact mul_lt_mul_of_pos_left hw hk
  · intro hz
    have hw : ‖k⁻¹ • (z - c')‖ < r := by
      rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk.le), inv_mul_lt_iff₀ hk]
    refine ⟨c + k⁻¹ • (z - c'), by rwa [add_sub_cancel_left], ?_⟩
    rw [hF _ (by rw [add_sub_cancel_left]; exact hw.le.trans hs.le), add_sub_cancel_left,
      smul_smul, mul_inv_cancel₀ hk.ne', one_smul, add_sub_cancel]

/-- **An axial model moved by a diffeomorphism of the plane** which commutes with conjugation and is
a similarity near the holes is an axial model. -/
theorem isAxialModel_comp (h : IsAxialModel W ι cen dir r) (hr : 0 < r) {F : ℂ ≃ₜ ℂ}
    (hF : IsRealDiffeo R F) (hR : R < 1) (hs : r < s) (hk : 0 < k)
    (hloc : ∀ y z, ‖z - cen y‖ ≤ s → F z = cen' y + k • (z - cen y)) :
    IsAxialModel W (F ∘ ι) cen' dir (k * r) := by
  have hcen : ∀ y, F (cen y) = cen' y := fun y => by
    rw [hloc y _ (by rw [sub_self, norm_zero]; linarith), sub_self, smul_zero, add_zero]
  have hout : ∀ z, ‖z‖ < 1 → ‖F z‖ < 1 := fun z hz => by
    by_contra hcon
    have h₁ := F.injective (hF.eq_of_le (F z) (hR.le.trans (not_lt.1 hcon)))
    rw [h₁] at hcon
    exact hcon hz
  obtain ⟨ε₁, hε₁, hin⟩ := h.inCollar_eq
  obtain ⟨ε₂, hε₂, hoc⟩ := h.outCollar_eq
  obtain ⟨δ, hδ, hκ⟩ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → r * kappa t < s ∧ R < kappa (-t) := by
    have hc : Continuous kappa := (contDiff_kappa (n := 0)).continuous
    have c₁ := ((continuous_const (y := r)).mul hc).continuousAt.eventually_lt
      (continuousAt_const (x := (0 : ℝ)) (y := s)) (by simpa [kappa_zero] using hs)
    have c₂ := (continuousAt_const (x := (0 : ℝ)) (y := R)).eventually_lt
      (hc.comp continuous_neg).continuousAt (by simpa [kappa_zero] using hR)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (c₁.and c₂)
    exact ⟨δ, hδ, fun t ht => hb (by simpa [Real.dist_eq] using ht)⟩
  refine ⟨h.isPlanarEmbedding.comp_isOrientedDiffeo hF.isOrientedDiffeo, ?_, fun y => ?_,
    fun y => ?_, ⟨min ε₁ δ, lt_min hε₁ hδ, fun t y ht => ?_⟩,
    ⟨min ε₂ δ, lt_min hε₂ hδ, fun t w ht => ?_⟩⟩
  · rw [range_comp, h.range_eq, Set.image_sdiff F.injective, image_iUnion,
      PlaneDiffeo.image_closedBall_of_fix hR.le hF.eq_of_le]
    simp only [image_ball_of_similarity hs hk (hloc _)]
  · obtain ⟨u, hu, hcu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ cen' y = ‖cen' y‖ * u := by
      refine ⟨Complex.exp ((cen' y).arg * Complex.I), Complex.norm_exp_ofReal_mul_I _,
        (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    have e := hloc y (cen y + (r : ℂ) * u) (by
      rw [add_sub_cancel_left, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact hs.le)
    have h₁ := hout (cen y + (r : ℂ) * u) (by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact h.inside y)
    rwa [e, add_sub_cancel_left, hcu, Complex.real_smul, ← mul_assoc, ← add_mul, norm_mul, hu,
      mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg
      (by positivity)] at h₁
  · rw [← hcen, ← hF.conj_eq, h.conj_cen]
  · rw [comp_apply, hin t y (ht.trans_le (min_le_left _ _)), hloc y _ (by
      rw [norm_polar_sub _ hr]
      refine (hκ _ ?_).1.le
      rw [abs_of_nonneg (halfLineCoord_nonneg t)]
      exact ht.trans_le (min_le_right _ _))]
    simp only [polar, add_sub_cancel_left, Complex.real_smul]
    push_cast
    ring
  · refine (congrArg F (hoc t w (ht.trans_le (min_le_left _ _)))).trans (hF.eq_of_le _ ?_)
    rw [← sub_zero (polar 0 1 (-halfLineCoord t, w)), norm_polar_sub 0 one_pos, one_mul]
    refine (hκ _ ?_).2.le
    rw [abs_of_nonneg (halfLineCoord_nonneg t)]
    exact ht.trans_le (min_le_right _ _)

/-- An axial model read through an isomorphism of bordisms is an axial model. -/
theorem isAxialModel_collarDiffeo {W' : BordismB M circle} (h : IsAxialModel W ι cen dir r)
    (P : CollarDiffeo W' W) : IsAxialModel W' (fun x => ι (P x)) cen dir r := by
  obtain ⟨ε₁, hε₁, hin⟩ := h.inCollar_eq
  obtain ⟨ε₂, hε₂, hout⟩ := h.outCollar_eq
  obtain ⟨η₁, hη₁, hPin⟩ := P.inCollar
  obtain ⟨η₂, hη₂, hPout⟩ := P.outCollar
  refine ⟨isPlanarEmbedding_iff.2 ⟨h.isPlanarEmbedding.isSmoothDomain.comp_diffeomorph
      P.toDiffeomorph, fun x => Manifold.Orientation.PreservesAt.comp
        (h.isPlanarEmbedding.preserves (P x)) (P.preserves x)
        (h.isPlanarEmbedding.2.1.mdifferentiable (by simp) _)
        (P.toDiffeomorph.mdifferentiable (by simp) _)⟩,
    (P.toDiffeomorph.surjective.range_comp ι).trans h.range_eq, h.inside, h.conj_cen,
    ⟨min ε₁ η₁, lt_min hε₁ hη₁, fun t y ht => ?_⟩, ⟨min ε₂ η₂, lt_min hε₂ hη₂, fun t w ht => ?_⟩⟩
  · exact (congrArg ι (hPin (t, y) (ht.trans_le (min_le_right _ _)))).trans
      (hin t y (ht.trans_le (min_le_left _ _)))
  · exact (congrArg ι (hPout (t, w) (ht.trans_le (min_le_right _ _)))).trans
      (hout t w (ht.trans_le (min_le_left _ _)))

end Plane

variable {X : CobBicat 1}

/-- A picture of a planar surface at the scale `δ`: an axial model with holes about the multiples of
`δ` given by the slots, in which the reflection is conjugation and the outgoing collar is polar. -/
structure IsPicture (f : X ⟶ CobBicat.of circle) (slot : X.as.carrier → ℕ)
    (dir : X.as.carrier → Circle) (τ : BordismB.carrier f → BordismB.carrier f) (δ : ℝ)
    (κ : BordismB.carrier f → ℂ) : Prop where
  /-- The picture is an axial model. -/
  isAxialModel : IsAxialModel f κ (fun y => ((δ * slot y : ℝ) : ℂ)) dir (δ / 20)
  /-- The reflection is conjugation. -/
  conj_eq : ∀ x, κ (τ x) = conj (κ x)
  /-- The outgoing collar is polar up to height `1 / 2`. -/
  outCollar_eq : ∀ p : EuclideanHalfSpace 1 × Circle, halfLineCoord p.1 ≤ 1 / 2 →
    κ (f.outCollar p) = polar 0 1 (-halfLineCoord p.1, p.2)

/-- The slots of the incoming circles of a planar surface onto the circle: the slot and the angle of
each point of the incoming end, a reflection of the surface over the map `ρ` of the incoming end,
and pictures at all small scales. -/
structure Slotted (f : X ⟶ CobBicat.of circle) (ρ : X.as.carrier → X.as.carrier) where
  /-- The number of slots. -/
  num : ℕ
  /-- The slot of a point of the incoming end. -/
  slot : X.as.carrier → ℕ
  /-- The angle of a point of the incoming end. -/
  dir : X.as.carrier → Circle
  /-- The reflection of the surface. -/
  refl : BordismB.carrier f → BordismB.carrier f
  /-- The slots are numbered from `0` on. -/
  slot_lt : ∀ y, slot y < num
  /-- The reflection keeps the collars. -/
  isReflection : IsReflection f ρ circleConj refl
  /-- There are pictures at all small scales. -/
  exists_picture : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ κ, IsPicture f slot dir refl δ κ

section Draws

variable {f g h : X ⟶ CobBicat.of circle} {ρ : X.as.carrier → X.as.carrier}

/-- The pictures of a surface with slots. -/
abbrev Slotted.IsPicture (s : Slotted f ρ) (δ : ℝ) (κ : BordismB.carrier f → ℂ) : Prop :=
  PlanarBook.IsPicture f s.slot s.dir s.refl δ κ

/-- The map `G` of the plane draws the 2-cell `η`: at each small scale, for all pictures of the two
surfaces, `η` is the class of an isomorphism which is `G` in the pictures. -/
def Draws (s : Slotted f ρ) (t : Slotted g ρ) (η : f ⟶ g) (G : ℂ → ℂ) : Prop :=
  ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ κ κ', s.IsPicture δ κ → t.IsPicture δ κ' →
    ∃ P : CollarDiffeo (M := X.as) (N := circle) f g,
      η = Class.ofDiffeo P ∧ ∀ x, κ' (P x) = δ * G (κ x / δ)

variable {s : Slotted f ρ} {t : Slotted g ρ} {u : Slotted h ρ}

/-- **Reflected cells are drawn by the identity.** -/
theorem draws_of_isReflectedCell {η : f ⟶ g}
    (hη : IsReflectedCell η ρ circleConj s.refl t.refl) (hs : t.slot = s.slot)
    (hd : t.dir = s.dir) : Draws s t η id := by
  filter_upwards [self_mem_nhdsWithin] with δ hδ κ κ' hκ hκ'
  have hδ : (0 : ℝ) < δ := hδ
  have h' := hκ'.isAxialModel
  rw [hs, hd] at h'
  obtain ⟨a, ψ, hψ, hψκ⟩ := hκ.isAxialModel.exists_isMappingCylinder h' (s := δ) (k := 1)
    (by positivity) (by linarith) one_pos (one_mul _) PlaneDiffeo.IsOrientedDiffeo.refl
    (fun _ _ => rfl) fun y z _ => by simp
  obtain ⟨P, hP, -⟩ := hψ.exists_eq_ofDiffeo
  obtain ⟨Q, hQ, hQτ⟩ := hη.exists_mapCyl
  have hPκ : ∀ x, κ' (P x) = κ x := fun x => by rw [hP, hψκ]; rfl
  refine ⟨P, ?_, fun x => ?_⟩
  · refine hQ.trans (ofDiffeo_eq_of_reflection hκ.isAxialModel hκ.conj_eq P Q (fun x => ?_) hQτ)
    exact hκ'.isAxialModel.isPlanarEmbedding.1
      (by rw [hPκ, hκ.conj_eq, hκ'.conj_eq, hPκ])
  · rw [hPκ, id, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hδ.ne')]

/-- The identity is drawn by the identity. -/
theorem draws_id (s : Slotted f ρ) : Draws s s (𝟙 f) id :=
  draws_of_isReflectedCell (isReflectedCell_id s.isReflection) rfl rfl

/-- Composites are drawn by composites. -/
theorem Draws.comp {η : f ⟶ g} {θ : g ⟶ h} {G H : ℂ → ℂ} (hη : Draws s t η G)
    (hθ : Draws t u θ H) : Draws s u (η ≫ θ) (H ∘ G) := by
  filter_upwards [hη, hθ, t.exists_picture, self_mem_nhdsWithin] with δ h₁ h₂ h₃ hδ κ κ'' hκ hκ''
  obtain ⟨κ', hκ'⟩ := h₃
  obtain ⟨P, rfl, hP⟩ := h₁ κ κ' hκ hκ'
  obtain ⟨Q, rfl, hQ⟩ := h₂ κ' κ'' hκ' hκ''
  refine ⟨P.trans Q, Class.vcomp_ofDiffeo P Q, fun x => ?_⟩
  rw [CollarDiffeo.trans_apply, hQ, hP,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (ne_of_gt hδ)), comp_apply]

/-- The inverse is drawn by the inverse. -/
theorem Draws.inv {η : f ≅ g} {G H : ℂ → ℂ} (hη : Draws s t η.hom G) (hH : LeftInverse H G) :
    Draws t s η.inv H := by
  filter_upwards [hη, self_mem_nhdsWithin] with δ h₁ hδ κ' κ hκ' hκ
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hδ)
  obtain ⟨P, hP, hPκ⟩ := h₁ κ κ' hκ hκ'
  refine ⟨P.symm, congrArg Iso.inv (Iso.ext hP : η = mapCyl P), fun x => ?_⟩
  have e := hPκ (P.symm x)
  rw [P.apply_symm_apply] at e
  rw [e, mul_div_cancel_left₀ _ hδ', hH, mul_div_cancel₀ _ hδ']

/-- Equal maps draw the same 2-cells. -/
theorem Draws.congr {η : f ⟶ g} {G H : ℂ → ℂ} (h : Draws s t η G) (e : ∀ p, G p = H p) :
    Draws s t η H :=
  funext e ▸ h

/-- **One pair of pictures for each scale is enough.** -/
theorem Draws.of_eventually {η : f ⟶ g} {G : ℂ → ℂ}
    (h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ κ κ', s.IsPicture δ κ ∧ t.IsPicture δ κ' ∧
      ∃ P : CollarDiffeo (M := X.as) (N := circle) f g,
        η = Class.ofDiffeo P ∧ ∀ x, κ' (P x) = δ * G (κ x / δ)) : Draws s t η G := by
  filter_upwards [h, draws_id s, draws_id t, self_mem_nhdsWithin] with δ h₁ h₂ h₃ hδ κ κ' hκ hκ'
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hδ)
  obtain ⟨κ₁, κ₁', hκ₁, hκ₁', P, rfl, hP⟩ := h₁
  obtain ⟨Q, hQ, hQκ⟩ := h₂ κ κ₁ hκ hκ₁
  obtain ⟨Q', hQ', hQκ'⟩ := h₃ κ₁' κ' hκ₁' hκ'
  refine ⟨(Q.trans P).trans Q', ?_, fun x => ?_⟩
  · rw [← Class.vcomp_ofDiffeo, ← Class.vcomp_ofDiffeo]
    exact (Class.id_vcomp _).symm.trans ((Class.vcomp_id _).symm.trans
      (congrArg₂ (fun a b => Class.vcomp (Class.vcomp a (Class.ofDiffeo P)) b) hQ hQ'))
  · rw [CollarDiffeo.trans_apply, CollarDiffeo.trans_apply, hQκ', hP, hQκ, id, id,
      mul_div_cancel₀ _ hδ', mul_div_cancel₀ _ hδ']

end Draws

end FurtherProofs.PlanarBook
