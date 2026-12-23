import Canon.Other.Proofs.Lemmas.Manifold.Relative.Homotopy
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CollarStretch
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# A graph pushed along an adapted collar

A graph that meets the collar of a bordism in framed vertical lines is, pushed along the collar,
itself off the part below height one, and there it is the vertical lines. So the graph is made up
of the pushed one and the lines, and a class of its complement is determined by what it is off the
collar.

## Main results

* `Canon.Bordism.HasAdaptedEnds.image_eq_union`,
  `Canon.Bordism.HasAdaptedEnds.strandsAlong_eq_union`;
* `Canon.Bordism.HasAdaptedEnds.exists_pushedClass`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

open Canon.Manifold CollarStretch

universe u v

/-- A tangent vector of a collar in coordinates. -/
abbrev CollarVector : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)

/-- The vector along the height of an arc that leaves the face (`true`) or runs into it. -/
def heightVector (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  (if b then (1 : ℝ) else -1) • EuclideanSpace.single 0 1

lemma exists_smul_heightVector (b : Bool) {w : EuclideanSpace ℝ (Fin 1)}
    (hw : 0 < (if b then (1 : ℝ) else -1) * w 0) :
    ∃ a : ℝ, 0 < a ∧ w = a • heightVector b := by
  refine ⟨_, hw, ?_⟩
  ext i
  rw [Subsingleton.elim i 0]
  simp only [heightVector]
  cases b <;> simp

lemma image_Ioi_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℝ} (hk : 0 < k) (v : V) :
    (fun a : ℝ ↦ a • k • v) '' Ioi 0 = (fun a : ℝ ↦ a • v) '' Ioi 0 := by
  ext u
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a * k, mul_pos ha hk, mul_smul a k v⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a / k, div_pos ha hk, by
      show (a / k) • k • v = _
      rw [smul_smul, div_mul_cancel₀ a hk.ne']⟩

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X Y : ClosedOrientedManifold 2} {B : Bordism X Y}
  {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier} {P : EndPoints κ Y}

variable (B P) in
/-- What the strand at the point `j` covers at height `z` of the collar. -/
def lineData (j : Fin P.num) (z : EuclideanHalfSpace 1) :
    κ × TangentBundle (collarModel 2) B.carrier × Set CollarVector :=
  (P.colour j,
    ⟨B.outCollar (P.point j, z),
      differential (collarModel 2) (collarModel 2) B.outCollar (P.point j, z) (P.vector j, 0)⟩,
    (fun a : ℝ ↦ a • differential (collarModel 2) (collarModel 2) B.outCollar
      (P.point j, z) (0, heightVector (P.starts j))) '' Ioi 0)

/-- Data at a point of the collar are those of a line if framing and velocity are. -/
lemma eq_lineData {c : κ} {m : B.carrier} {v u : CollarVector} {j : Fin P.num}
    {z : EuclideanHalfSpace 1} {w : EuclideanSpace ℝ (Fin 1)} (hc : c = P.colour j)
    (hm : m = B.outCollar (P.point j, z))
    (hv : v = differential (collarModel 2) (collarModel 2) B.outCollar (P.point j, z)
      (P.vector j, 0))
    (hu : u = differential (collarModel 2) (collarModel 2) B.outCollar (P.point j, z) (0, w))
    (hw : 0 < (if P.starts j then (1 : ℝ) else -1) * w 0) :
    ((c, ⟨m, v⟩, (fun a : ℝ ↦ a • u) '' Ioi 0) :
      κ × TangentBundle (collarModel 2) B.carrier × Set CollarVector) = B.lineData P j z := by
  subst hc hm hv hu
  obtain ⟨a, ha, hwa⟩ := exists_smul_heightVector _ hw
  set L := differential (collarModel 2) (collarModel 2) B.outCollar (P.point j, z)
  have he : L ((0 : EuclideanSpace ℝ (Fin 2)), w) = a • L (0, heightVector (P.starts j)) := by
    rw [hwa]
    exact (congrArg L (Prod.ext (smul_zero a).symm rfl :
      ((0 : EuclideanSpace ℝ (Fin 2)), a • heightVector (P.starts j)) =
        a • ((0 : EuclideanSpace ℝ (Fin 2)), heightVector (P.starts j)))).trans (L.map_smul a _)
  show _ = (_, _, _)
  rw [he, image_Ioi_smul ha]

lemma differential_id_apply (m : B.carrier) (v : CollarVector) :
    differential (collarModel 2) (collarModel 2) (id : B.carrier → B.carrier) m v = v := by
  rw [differential, mfderiv_id]
  rfl

lemma differential_push_of_notMem {m : B.carrier} (hm : m ∉ range B.outCollar)
    (v : CollarVector) :
    differential (collarModel 2) (collarModel 2) (push B.outCollar) m v = v := by
  rw [differential, (B.eventually_push_eq (m := m)
    fun h ↦ hm (image_subset_range _ _ h)).mfderiv_eq, mfderiv_id]
  rfl

lemma pushData_of_notMem {e : G.Strand} {t : ℝ} (hr : G.curve e t ∉ range B.outCollar) :
    ((G.strandColour e,
      ⟨push B.outCollar (G.curve e t),
        differential (collarModel 2) (collarModel 2) (push B.outCollar)
          (G.curve e t) (G.band e t).2⟩,
      (fun a : ℝ ↦ a • differential (collarModel 2) (collarModel 2) (push B.outCollar)
        (G.curve e t) (G.velocity e t)) '' Ioi 0) :
        κ × TangentBundle (collarModel 2) B.carrier × Set CollarVector) =
      (G.strandColour e,
        ⟨id (G.curve e t),
          differential (collarModel 2) (collarModel 2) id (G.curve e t) (G.band e t).2⟩,
        (fun a : ℝ ↦ a • differential (collarModel 2) (collarModel 2) id
          (G.curve e t) (G.velocity e t)) '' Ioi 0) :=
  Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext (push_of_notMem hr) (heq_of_eq
      ((differential_push_of_notMem hr _).trans (differential_id_apply _ _).symm)))
    (congrArg (fun v : CollarVector ↦ (fun a : ℝ ↦ a • v) '' Ioi 0)
      ((differential_push_of_notMem hr _).trans (differential_id_apply _ _).symm)))

/-- What the line at the point `j` covers in the cylinder laid into the collar. -/
lemma cylinderData (j : Fin P.num) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((P.colour j,
      ⟨cylinderPart B.outCollar (P.point j, segmentHeight (P.starts j) t),
        differential (collarModel 2) (collarModel 2) (cylinderPart B.outCollar)
          (P.point j, segmentHeight (P.starts j) t) (P.vector j, (0 : EuclideanSpace ℝ (Fin 1)))⟩,
      (fun a : ℝ ↦ a • differential (collarModel 2) (collarModel 2)
        (cylinderPart B.outCollar) (P.point j, segmentHeight (P.starts j) t)
        (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u ↦ (P.point j, segmentHeight (P.starts j) u))
          (Icc 0 1) t (1 : ℝ))) '' Ioi 0) :
        κ × TangentBundle (collarModel 2) B.carrier × Set CollarVector) =
      B.lineData P j (cylinderCoord (segmentHeight (P.starts j) t)) := by
  set b := P.starts j with hb
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt
  have hh := (DecoratedSurface.contMDiffOn_segmentHeight b t ht).mdifferentiableWithinAt (by simp)
  set w : EuclideanSpace ℝ (Fin 1) :=
    mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (segmentHeight b) (Icc 0 1) t (1 : ℝ) with hw
  refine eq_lineData (w := differential (𝓡∂ 1) (𝓡∂ 1) cylinderCoord (segmentHeight b t) w)
    rfl rfl ?_ ?_ ?_
  · refine (B.differential_cylinderPart (P.point j, _) (P.vector j, 0)).trans ?_
    rw [map_zero]
  · have hv : (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u ↦ (P.point j, segmentHeight b u))
        (Icc 0 1) t (1 : ℝ) : CollarVector) = (0, w) := by
      rw [mfderivWithin_prodMk (f := fun _ : ℝ ↦ P.point j) mdifferentiableWithinAt_const hh hu,
        mfderivWithin_const]
      rfl
    rw [hv]
    exact B.differential_cylinderPart (P.point j, _) (0, w)
  · have hcc := contMDiff_cylinderCoord.mdifferentiable (by simp) (segmentHeight b t)
    have h₁ := mfderiv_comp_mfderivWithin t
      ((hasMFDerivAt_halfLineCoord _).mdifferentiableAt.comp _ hcc) hh hu
    rw [mfderiv_comp _ (hasMFDerivAt_halfLineCoord _).mdifferentiableAt hcc,
      (hasMFDerivAt_halfLineCoord _).mfderiv, mfderivWithin_congr
      (f₁ := (halfLineCoord ∘ cylinderCoord) ∘ segmentHeight b)
      (f := fun u : ℝ ↦ if b then u else 1 - u)
      (fun u hu' ↦ ?_) ?_] at h₁
    · have h₂ := DFunLike.congr_fun h₁ (1 : ℝ)
      have hd : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ ↦ if b then u else 1 - u) (Icc 0 1) t
          (1 : ℝ) = (if b then 1 else -1 : ℝ) := by
        rw [mfderivWithin_eq_fderivWithin]
        show fderivWithin ℝ (fun u : ℝ ↦ if b then u else 1 - u) (Icc 0 1) t (1 : ℝ) = _
        cases b <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
          rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc one_pos t ht) (by fun_prop)] <;>
          simp [fderiv_eq_smul_deriv]
      have h₃ : (if b then 1 else -1 : ℝ) =
          differential (𝓡∂ 1) (𝓡∂ 1) cylinderCoord (segmentHeight b t) w 0 := hd.symm.trans h₂
      rw [← hb, ← h₃]
      cases b <;> norm_num
    all_goals
      simp only [comp_apply, halfLineCoord_cylinderCoord]
      first | rw [coe_segmentHeight _ hu'] | rw [coe_segmentHeight _ ht]
      cases b <;> simp

namespace HasAdaptedEnds

variable (hB : B.HasAdaptedEnds G P)
include hB

lemma eq_line_of_mem_image {m : B.carrier} (hm : m ∈ G.image) (hr : m ∈ range B.outCollar) :
    ∃ j z, m = B.outCollar (P.point j, z) := by
  rcases hm with h | h
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
    obtain ⟨j, z, -, hjz, -⟩ := hB.strand e t ht hr
    exact ⟨j, z, hjz⟩
  · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 h
    exact absurd hr (hB.coupon_notMem k p hp)

lemma mem_image_collar {x : Y.carrier} {z z' : EuclideanHalfSpace 1}
    (h : B.outCollar (x, z') ∈ G.image) : B.outCollar (x, z) ∈ G.image := by
  obtain ⟨j, w, hjw⟩ := hB.eq_line_of_mem_image h ⟨_, rfl⟩
  obtain rfl : x = P.point j := congrArg Prod.fst (hB.isOpenEmbedding.injective hjw)
  exact hB.line_mem j z

/-- The graph meets the collar over the points alone. -/
lemma mem_range_point {x : Y.carrier} {z : EuclideanHalfSpace 1}
    (h : B.outCollar (x, z) ∈ G.image) : x ∈ range P.point := by
  obtain ⟨j, w, hjw⟩ := hB.eq_line_of_mem_image h ⟨_, rfl⟩
  exact ⟨j, (congrArg Prod.fst (hB.isOpenEmbedding.injective hjw)).symm⟩

/-- A strand in the collar covers a line. -/
lemma exists_lineData {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e)
    (hr : G.curve e t ∈ range B.outCollar) :
    ∃ j z, ∃ w : EuclideanSpace ℝ (Fin 1), G.strandColour e = P.colour j ∧
      G.curve e t = B.outCollar (P.point j, z) ∧
      ((G.band e t).2 : CollarVector) = differential (collarModel 2) (collarModel 2)
        B.outCollar (P.point j, z) (P.vector j, 0) ∧
      G.velocity e t = differential (collarModel 2) (collarModel 2)
        B.outCollar (P.point j, z) ((0 : EuclideanSpace ℝ (Fin 2)), w) ∧
      0 < (if P.starts j then (1 : ℝ) else -1) * w 0 := by
  obtain ⟨j, z, w, h₁, h₂, h₃, h₄⟩ := hB.strand e t ht hr
  exact ⟨j, z, w, h₂, h₁, hB.framing e t ht j z h₁, h₃, h₄⟩

/-- Every line is covered. -/
lemma lineData_mem (j : Fin P.num) (z : EuclideanHalfSpace 1) :
    B.lineData P j z ∈ G.strandsAlong (collarModel 2) id univ := by
  rcases hB.line_mem j z with h | h
  · obtain ⟨e, t, ht, hc⟩ := mem_iUnion.1 h
    obtain ⟨i, z', w, h₁, h₂, h₃, h₄, h₅⟩ := hB.exists_lineData ht ⟨_, hc.symm⟩
    obtain ⟨hp, rfl⟩ := Prod.ext_iff.1 (hB.isOpenEmbedding.injective (hc.symm.trans h₂))
    obtain rfl := P.injective_point hp
    exact ⟨e, t, ht, mem_univ _, (eq_lineData h₁ h₂
      ((differential_id_apply _ _).trans h₃) ((differential_id_apply _ _).trans h₄) h₅).symm⟩
  · obtain ⟨k, p, hp, hc⟩ := mem_iUnion.1 h
    exact absurd ⟨_, hc.symm⟩ (hB.coupon_notMem k p hp)

lemma push_mem_image_iff {m : B.carrier} : push B.outCollar m ∈ G.image ↔ m ∈ G.image := by
  by_cases h : m ∈ range B.outCollar
  · obtain ⟨⟨x, z⟩, rfl⟩ := h
    rw [push_apply hB.isOpenEmbedding]
    exact ⟨hB.mem_image_collar, hB.mem_image_collar⟩
  · rw [push_of_notMem h]

lemma retract_mem_image_iff (u : ℝ) {m : B.carrier} :
    retract B.outCollar u m ∈ G.image ↔ m ∈ G.image := by
  by_cases h : m ∈ range B.outCollar
  · obtain ⟨⟨x, z⟩, rfl⟩ := h
    rw [retract_apply hB.isOpenEmbedding]
    exact ⟨hB.mem_image_collar, hB.mem_image_collar⟩
  · rw [retract_of_notMem u h]

/-- The graph is the pushed graph and the lines below height one. -/
lemma image_eq_union : G.image = push B.outCollar '' G.image ∪
    cylinderPart B.outCollar '' (Prod.fst ⁻¹' range P.point) := by
  ext m
  constructor
  · intro hm
    rcases (range_union hB.isOpenEmbedding).ge (mem_univ m) with ⟨a, rfl⟩ | ⟨⟨x, t⟩, rfl⟩
    · exact Or.inl ⟨a, hB.push_mem_image_iff.1 hm, rfl⟩
    · exact Or.inr ⟨(x, t), hB.mem_range_point hm, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨⟨x, t⟩, ⟨j, rfl⟩, rfl⟩)
    · exact hB.push_mem_image_iff.2 ha
    · exact hB.line_mem j _

lemma pushData_of_mem {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e)
    (hr : G.curve e t ∈ range B.outCollar) :
    ∃ j z, G.curve e t = B.outCollar (P.point j, z) ∧
    ((G.strandColour e,
      ⟨push B.outCollar (G.curve e t),
        differential (collarModel 2) (collarModel 2) (push B.outCollar)
          (G.curve e t) (G.band e t).2⟩,
      (fun a : ℝ ↦ a • differential (collarModel 2) (collarModel 2) (push B.outCollar)
        (G.curve e t) (G.velocity e t)) '' Ioi 0) :
        κ × TangentBundle (collarModel 2) B.carrier × Set CollarVector) =
      B.lineData P j (pushCoord z) := by
  obtain ⟨j, z, w, h₁, h₂, h₃, h₄, h₅⟩ := hB.exists_lineData ht hr
  refine ⟨j, z, h₂, eq_lineData (w := differential (𝓡∂ 1) (𝓡∂ 1) pushCoord z w) h₁
    ((congrArg _ h₂).trans (push_apply hB.isOpenEmbedding _)) ?_ ?_ ?_⟩
  · rw [h₃, h₂]
    refine (B.differential_push_collar (P.point j, z) (P.vector j, 0)).trans ?_
    rw [map_zero]
  · rw [h₄, h₂]
    exact B.differential_push_collar (P.point j, z) (0, w)
  · rw [differential_pushCoord, ← mul_assoc, mul_comm _ (deriv stretch _), mul_assoc]
    exact mul_pos (deriv_stretch_pos _) h₅

/-- The strands cover what their images under the push and the lines below height one cover. -/
lemma strandsAlong_eq_union : G.strandsAlong (collarModel 2) id univ =
    G.strandsAlong (collarModel 2) (push B.outCollar) univ ∪
      {q | ∃ j, ∃ t ∈ Icc (0 : ℝ) 1,
        B.lineData P j (cylinderCoord (segmentHeight (P.starts j) t)) = q} := by
  ext q
  constructor
  · rintro ⟨e, t, ht, -, rfl⟩
    by_cases hr : G.curve e t ∈ range B.outCollar
    · obtain ⟨j, z, w, h₁, h₂, h₃, h₄, h₅⟩ := hB.exists_lineData ht hr
      have he := eq_lineData h₁ h₂ ((differential_id_apply (G.curve e t) _).trans h₃)
        ((differential_id_apply (G.curve e t) _).trans h₄) h₅
      erw [he]
      rcases le_or_gt 1 (halfLineCoord z) with hz | hz
      · left
        let z' := halfLineMk (stretchDiffeomorph.symm (halfLineCoord z))
        have hz' : pushCoord z' = z := by
          refine halfLineCoord_injective ?_
          have h0 : 0 ≤ stretchDiffeomorph.symm (halfLineCoord z) := by
            rw [← strictMono_stretch.le_iff_le, stretch_of_le zero_le_one, zero_add]
            exact hz.trans (stretchDiffeomorph.apply_symm_apply _).ge
          rw [halfLineCoord_pushCoord, halfLineCoord_mk, max_eq_left h0]
          exact stretchDiffeomorph.apply_symm_apply _
        rcases hB.line_mem j z' with h | h
        · obtain ⟨e', t', ht', hc⟩ := mem_iUnion.1 h
          obtain ⟨i, z'', hi, hq⟩ := hB.pushData_of_mem ht' ⟨_, hc.symm⟩
          obtain ⟨hp, hz''⟩ := Prod.ext_iff.1 (hB.isOpenEmbedding.injective (hc.symm.trans hi))
          obtain rfl := P.injective_point hp
          dsimp only at hz''
          exact ⟨e', t', ht', mem_univ _, by rw [hq, ← hz'', hz']⟩
        · obtain ⟨k, p, hp, hc⟩ := mem_iUnion.1 h
          exact absurd ⟨_, hc.symm⟩ (hB.coupon_notMem k p hp)
      · right
        let s : ℝ := if P.starts j then halfLineCoord z else 1 - halfLineCoord z
        have hs : s ∈ Icc (0 : ℝ) 1 := by
          show (if _ then _ else _) ∈ Icc (0 : ℝ) 1
          cases P.starts j <;> simp <;> constructor <;> linarith [halfLineCoord_nonneg z]
        have hz' : cylinderCoord (segmentHeight (P.starts j) s) = z := by
          refine halfLineCoord_injective ?_
          rw [halfLineCoord_cylinderCoord, coe_segmentHeight _ hs]
          cases h : P.starts j <;> simp [s, h]
        exact ⟨j, s, hs, by rw [hz']⟩
    · exact Or.inl ⟨e, t, ht, mem_univ _, (pushData_of_notMem hr).symm⟩
  · rintro (⟨e, t, ht, -, rfl⟩ | ⟨j, t, -, rfl⟩)
    · by_cases hr : G.curve e t ∈ range B.outCollar
      · obtain ⟨j, z, -, hq⟩ := hB.pushData_of_mem ht hr
        rw [hq]
        exact hB.lineData_mem j _
      · exact ⟨e, t, ht, mem_univ _, pushData_of_notMem hr⟩
    · exact hB.lineData_mem j _

/-- The coupons are not moved by the push. -/
lemma couponsAlong_push : G.couponsAlong (push B.outCollar) = G.couponsAlong id := by
  refine congrArg range (funext fun k ↦ Prod.ext rfl (funext fun p ↦ ?_))
  exact push_of_notMem (hB.coupon_notMem k p p.2)

lemma retract_one_push (m : B.carrier) : retract B.outCollar 1 (push B.outCollar m) = m := by
  by_cases h : m ∈ range B.outCollar
  · obtain ⟨q, rfl⟩ := h
    rw [push_apply hB.isOpenEmbedding, retract_apply hB.isOpenEmbedding, retractCoord_pushCoord]
  · rw [push_of_notMem h, retract_of_notMem 1 h]

lemma retract_eq_self {u : ℝ} (hu : 0 ≤ u) {m : B.carrier}
    (hm : m ∈ range B.outCollar → m ∈ range B.outFace) : retract B.outCollar u m = m := by
  by_cases h : m ∈ range B.outCollar
  · obtain ⟨y, rfl⟩ := hm h
    show retract B.outCollar u (B.outCollar (y, 0)) = _
    rw [retract_apply hB.isOpenEmbedding, retractCoord_bottom hu]
    rfl
  · exact retract_of_notMem u h

/-- The homotopy of the complement of the graph back along the collar. -/
def complementRetract : C(ℝ × ↥G.imageᶜ, ↥G.imageᶜ) :=
  ⟨fun p ↦ ⟨retract B.outCollar p.1 p.2.1,
    fun h ↦ p.2.2 ((hB.retract_mem_image_iff p.1).1 h)⟩,
    ((continuous_retract hB.isOpenEmbedding).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

/-- A class of the complement relative to points that lie in the face or off the collar is the
restriction of one that is also relative to the pushed points, which the push pulls back to it
and which a map into the cylinder in the collar sees through its projection to the face. -/
theorem exists_pushedClass {A : Type} [AddCommGroup A] {s : Set B.carrier}
    (hs : ∀ m ∈ s, m ∈ range B.outCollar → m ∈ range B.outFace)
    (d : RelativeCohomologyOne ↥G.imageᶜ A (Subtype.val ⁻¹' s)) :
    ∃ c : RelativeCohomologyOne ↥G.imageᶜ A (Subtype.val ⁻¹' (s ∪ push B.outCollar '' s)),
      RelativeCohomologyOne.map (ContinuousMap.id ↥G.imageᶜ) (fun _ h ↦ Or.inl h :
        MapsTo (ContinuousMap.id ↥G.imageᶜ) (Subtype.val ⁻¹' s) _) c = d ∧
      (∀ (f : C(↥G.imageᶜ, ↥G.imageᶜ))
        (hf : MapsTo f (Subtype.val ⁻¹' s) (Subtype.val ⁻¹' (s ∪ push B.outCollar '' s))),
        (∀ p, (f p).1 = push B.outCollar p.1) → RelativeCohomologyOne.map f hf c = d) ∧
      ∀ {Z : Type} [TopologicalSpace Z] {t : Set Z} (f : C(Z, ↥G.imageᶜ))
        (hf : MapsTo f t (Subtype.val ⁻¹' (s ∪ push B.outCollar '' s))) (g : C(Z, ↥G.imageᶜ))
        (hg : MapsTo g t (Subtype.val ⁻¹' s)),
        (∀ z, ∃ y τ, (f z).1 = cylinderPart B.outCollar (y, τ) ∧ (g z).1 = B.outFace y) →
          RelativeCohomologyOne.map f hf c = RelativeCohomologyOne.map g hg d := by
  let ρ : C(↥G.imageᶜ, ↥G.imageᶜ) :=
    hB.complementRetract.comp ((ContinuousMap.const _ (1 : ℝ)).prodMk (ContinuousMap.id _))
  have hρ : MapsTo ρ (Subtype.val ⁻¹' (s ∪ push B.outCollar '' s)) (Subtype.val ⁻¹' s) := by
    rintro p (h | ⟨m, hm, he⟩) <;> show retract B.outCollar 1 p.1 ∈ s
    · rwa [hB.retract_eq_self zero_le_one (hs _ h)]
    · rwa [← he, hB.retract_one_push]
  refine ⟨RelativeCohomologyOne.map ρ hρ d, ?_, fun f hf hfp ↦ ?_,
    fun {Z} _ {t} f hf g hg h ↦ ?_⟩
  · refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_
    refine ((RelativeCohomologyOne.map_eq_of_homotopy (mapsTo_id _) _
      { toFun := fun q ↦ hB.complementRetract ((q.1 : ℝ), q.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun m ↦ Subtype.ext ?_
        map_one_left := fun m ↦ rfl } (fun u m hm ↦ ?_) d).symm.trans
      (RelativeCohomologyOne.map_id _))
    · show retract B.outCollar 0 m.1 = m.1
      by_cases h : m.1 ∈ range B.outCollar
      · obtain ⟨q, hq⟩ := h
        rw [← hq, retract_apply hB.isOpenEmbedding, retractCoord_zero]
      · exact retract_of_notMem 0 h
    · show retract B.outCollar u m.1 ∈ s
      rwa [hB.retract_eq_self u.2.1 (hs _ hm)]
  · refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((RelativeCohomologyOne.map_congr (g := ContinuousMap.id _)
        (ContinuousMap.ext fun p ↦ Subtype.ext ?_) _ (mapsTo_id _) _).trans
          (RelativeCohomologyOne.map_id _))
    show retract B.outCollar 1 (f p).1 = p.1
    rw [hfp, hB.retract_one_push]
  · refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      (RelativeCohomologyOne.map_congr (ContinuousMap.ext fun z ↦ Subtype.ext ?_) _ _ _)
    obtain ⟨y, τ, hfz, hgz⟩ := h z
    show retract B.outCollar 1 (f z).1 = (g z).1
    rw [hfz, hgz, cylinderPart, retract_apply hB.isOpenEmbedding, retractCoord_cylinderCoord]
    rfl

end HasAdaptedEnds

end Canon.Bordism

end
