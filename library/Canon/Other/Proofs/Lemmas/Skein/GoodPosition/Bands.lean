import Canon.Other.Proofs.Skein.Stated.Tangle
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Bands of lines in a surface and coordinates over them

A level band is an embedded plane in a surface whose closed strips are closed in the surface. Its
lines of constant first coordinate are the levels. In the thickening it gives coordinates
`(x, t + i h)` of the level, the place on the line and the height, and so coordinates of framed
points.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- A smooth open embedding of the plane in a surface with invertible differentials, such that the
image of a strip over a compact interval of levels is closed in the surface. -/
structure LevelBand (F : Type*) [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] where
  /-- The embedding: the first coordinate is the level. -/
  toFun : ℝ × ℝ → F
  isOpenEmbedding : Topology.IsOpenEmbedding toFun
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ toFun
  bijective_mfderiv : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) toFun q)
  isClosed_strip : ∀ a b : ℝ, IsClosed (toFun '' (Icc a b ×ˢ univ))

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

namespace LevelBand

variable (b : LevelBand F)

/-- The points of the surface in the band. -/
def range : Set F := Set.range b.toFun

/-- A band is open in the surface. -/
lemma isOpen_range : IsOpen b.range := b.isOpenEmbedding.isOpen_range

/-- The level of a point of the band. -/
def level (x : F) : ℝ := (invFun b.toFun x).1

/-- The level of an image point is its first coordinate. -/
lemma level_toFun (q : ℝ × ℝ) : b.level (b.toFun q) = q.1 := by
  rw [level, leftInverse_invFun b.isOpenEmbedding.injective q]

/-- The closed strip of the levels in `Icc a c`. -/
def strip (a c : ℝ) : Set F := b.toFun '' (Icc a c ×ˢ univ)

/-- A strip consists of the points of the band with level in its interval. -/
lemma mem_strip {a c : ℝ} {x : F} :
    x ∈ b.strip a c ↔ x ∈ b.range ∧ b.level x ∈ Icc a c := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, rfl⟩, by rw [level_toFun]; exact hq.1⟩
  · rintro ⟨⟨q, rfl⟩, hq⟩
    exact ⟨q, ⟨by rwa [level_toFun] at hq, trivial⟩, rfl⟩

/-- A strip lies in its band. -/
lemma strip_subset_range (a c : ℝ) : b.strip a c ⊆ b.range := fun _ hx => (b.mem_strip.1 hx).1

/-- A larger interval of levels gives a larger strip. -/
lemma strip_mono {a a' c c' : ℝ} (ha : a' ≤ a) (hc : c ≤ c') : b.strip a c ⊆ b.strip a' c' :=
  image_mono (prod_mono (Icc_subset_Icc ha hc) subset_rfl)

/-- A point of a band is an interior point of the surface. -/
lemma isInteriorPoint [IsManifold (𝓡∂ 2) ∞ F] {x : F} (hx : x ∈ b.range) :
    (𝓡∂ 2).IsInteriorPoint x := by
  obtain ⟨q, rfl⟩ := hx
  exact ((b.contMDiff q).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (b.bijective_mfderiv q).2 (BoundarylessManifold.isInteriorPoint)

/-- The thickened band: `(x, t + i h)` goes to the point at level `x` and place `t`, at height
`h`. -/
def thick (q : ℝ × ℂ) : F × ℝ := (b.toFun (q.1, q.2.re), q.2.im)

/-- The coordinates of a point over the band. -/
def thickInv (z : F × ℝ) : ℝ × ℂ :=
  ((invFun b.toFun z.1).1, ⟨(invFun b.toFun z.1).2, z.2⟩)

/-- The coordinates invert the thickened band. -/
lemma thickInv_thick (q : ℝ × ℂ) : b.thickInv (b.thick q) = q := by
  simp [thickInv, thick, leftInverse_invFun b.isOpenEmbedding.injective _]

/-- The thickened band inverts the coordinates over the band. -/
lemma thick_thickInv {z : F × ℝ} (hz : z.1 ∈ b.range) : b.thick (b.thickInv z) = z := by
  obtain ⟨q, hq⟩ := hz
  refine Prod.ext ?_ rfl
  simp only [thickInv, thick, ← hq, leftInverse_invFun b.isOpenEmbedding.injective q]

/-- The plane coordinates of `(x, t + i h)`. -/
def planePart : ℝ × ℂ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))

/-- The height of `(x, t + i h)`. -/
def heightPart : ℝ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)

/-- The thickened band is smooth. -/
lemma contMDiff_thick : ContMDiff 𝓘(ℝ, ℝ × ℂ) thickeningModel ∞ b.thick :=
  (b.contMDiff.comp planePart.contDiff.contMDiff).prodMk heightPart.contDiff.contMDiff

/-- The coordinates are smooth over the band. -/
lemma contMDiffAt_thickInv [IsManifold (𝓡∂ 2) ∞ F] {z : F × ℝ} (hz : z.1 ∈ b.range) :
    ContMDiffAt thickeningModel 𝓘(ℝ, ℝ × ℂ) ∞ b.thickInv z := by
  obtain ⟨q, hq⟩ := hz
  have hi : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (invFun b.toFun) z.1 :=
    hq ▸ contMDiffAt_invFun b.contMDiff b.isOpenEmbedding (b.bijective_mfderiv q)
  have hc : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => (p.1.1, (⟨p.1.2, p.2⟩ : ℂ)) := by
    refine contDiff_fst.fst.prodMk ?_
    have : (fun p : (ℝ × ℝ) × ℝ => (⟨p.1.2, p.2⟩ : ℂ)) =
        fun p => Complex.equivRealProdCLM.symm (p.1.2, p.2) := funext fun p => by
      apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
    rw [this]
    exact Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_fst.snd.prodMk contDiff_snd)
  exact hc.contMDiff.contMDiffAt.comp z ((hi.comp z contMDiffAt_fst).prodMk_space contMDiffAt_snd)

/-- The differential of the coordinates inverts that of the thickened band. -/
lemma mfderiv_thickInv_thick [IsManifold (𝓡∂ 2) ∞ F] (q v : ℝ × ℂ) :
    mfderiv thickeningModel 𝓘(ℝ, ℝ × ℂ) b.thickInv (b.thick q)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) thickeningModel b.thick q v) = v := by
  have h := mfderiv_comp q ((b.contMDiffAt_thickInv ⟨_, rfl⟩).mdifferentiableAt (by simp))
    ((b.contMDiff_thick q).mdifferentiableAt (by simp))
  rw [show b.thickInv ∘ b.thick = id from funext b.thickInv_thick, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

/-- The differential of the thickened band inverts that of the coordinates. -/
lemma mfderiv_thick_thickInv [IsManifold (𝓡∂ 2) ∞ F] {z : F × ℝ} (hz : z.1 ∈ b.range)
    (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) thickeningModel b.thick (b.thickInv z)
      (mfderiv thickeningModel 𝓘(ℝ, ℝ × ℂ) b.thickInv z v) = v := by
  have h := mfderiv_comp z ((b.contMDiff_thick _).mdifferentiableAt (by simp))
    ((b.contMDiffAt_thickInv hz).mdifferentiableAt (by simp))
  have he : b.thick ∘ b.thickInv =ᶠ[𝓝 z] id := by
    filter_upwards [(b.isOpen_range.preimage continuous_fst).mem_nhds hz] with y hy
    exact b.thick_thickInv hy
  rw [he.mfderiv_eq, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

/-- The differential of the coordinates is injective over the band. -/
lemma injective_mfderiv_thickInv [IsManifold (𝓡∂ 2) ∞ F] {z : F × ℝ} (hz : z.1 ∈ b.range) :
    Injective (mfderiv thickeningModel 𝓘(ℝ, ℝ × ℂ) b.thickInv z) := fun v w h => by
  rw [← b.mfderiv_thick_thickInv hz v, ← b.mfderiv_thick_thickInv hz w, h]

/-- Linear independence of a pair of tangent vectors over the band may be checked in its
coordinates. -/
lemma linearIndependent_coords_iff [IsManifold (𝓡∂ 2) ∞ F] {z : F × ℝ} (hz : z.1 ∈ b.range)
    (v w : TangentSpace thickeningModel z) :
    LinearIndependent ℝ (M := ℝ × ℂ) ![mfderiv thickeningModel 𝓘(ℝ, ℝ × ℂ) b.thickInv z v,
        mfderiv thickeningModel 𝓘(ℝ, ℝ × ℂ) b.thickInv z w] ↔ LinearIndependent ℝ ![v, w] := by
  rw [show (![mfderiv thickeningModel 𝓘(ℝ, ℝ × ℂ) b.thickInv z v,
      mfderiv thickeningModel 𝓘(ℝ, ℝ × ℂ) b.thickInv z w] : Fin 2 → ℝ × ℂ) =
      (mfderiv thickeningModel 𝓘(ℝ, ℝ × ℂ) b.thickInv z).toLinearMap ∘ ![v, w] from
        funext fun i => by fin_cases i <;> rfl]
  exact LinearMap.linearIndependent_iff _
    (LinearMap.ker_eq_bot.2 (b.injective_mfderiv_thickInv hz))

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The position and the vector of a framed point in the coordinates of the band. -/
def coords (p : FramedPoint F) : (ℝ × ℂ) × (ℝ × ℂ) :=
  (b.thickInv p.proj, mfderiv thickeningModel 𝓘(ℝ, ℝ × ℂ) b.thickInv p.proj p.2)

/-- The framed point with given coordinates. -/
def point (c : (ℝ × ℂ) × (ℝ × ℂ)) : FramedPoint F :=
  tangentMap 𝓘(ℝ, ℝ × ℂ) thickeningModel b.thick ⟨c.1, c.2⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The base point of the framed point with given coordinates. -/
lemma proj_point (c : (ℝ × ℂ) × (ℝ × ℂ)) : (b.point c).proj = b.thick c.1 := rfl

/-- The framed point with given coordinates has these coordinates. -/
lemma coords_point (c : (ℝ × ℂ) × (ℝ × ℂ)) : b.coords (b.point c) = c :=
  Prod.ext (b.thickInv_thick c.1) (b.mfderiv_thickInv_thick c.1 c.2)

/-- A framed point over the band is determined by its coordinates. -/
lemma point_coords {p : FramedPoint F} (hp : p.proj.1 ∈ b.range) :
    b.point (b.coords p) = p :=
  TotalSpace.ext (b.thick_thickInv hp) (heq_of_eq (b.mfderiv_thick_thickInv hp p.2))

/-- Framed points depend smoothly on their coordinates. -/
lemma contMDiff_point : ContMDiff 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) thickeningModel.tangent ∞ b.point :=
  (b.contMDiff_thick.contMDiff_tangentMap (m := ∞) le_rfl).comp
    contMDiff_tangentBundleModelSpaceHomeomorph_symm

/-- The coordinates of framed points are smooth over the band. -/
lemma contMDiffAt_coords {p : FramedPoint F} (hp : p.proj.1 ∈ b.range) :
    ContMDiffAt thickeningModel.tangent 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ∞ b.coords p := by
  set O : Set (F × ℝ) := Prod.fst ⁻¹' b.range
  have hO : IsOpen O := b.isOpen_range.preimage continuous_fst
  have hf : ContMDiffOn thickeningModel 𝓘(ℝ, ℝ × ℂ) ∞ b.thickInv O := fun z hz =>
    (b.contMDiffAt_thickInv hz).contMDiffWithinAt
  have h := (hf.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hO.uniqueMDiffOn).congr
    fun q hq => (tangentMapWithin_eq_tangentMap (hO.uniqueMDiffWithinAt hq)
      ((b.contMDiffAt_thickInv hq).mdifferentiableAt (by simp))).symm
  exact ((contMDiff_tangentBundleModelSpaceHomeomorph.comp_contMDiffOn h).congr
    fun q _ => rfl).contMDiffAt ((hO.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hp)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of the thickened band, by components. -/
lemma mfderiv_thick_apply (q v : ℝ × ℂ) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) thickeningModel b.thick q v =
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b.toFun (planePart q) (planePart v), v.2.im) :
        EuclideanSpace ℝ (Fin 2) × ℝ) := by
  have h₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 2) (fun p => b.toFun (planePart p)) q :=
    ((b.contMDiff.comp planePart.contDiff.contMDiff) q).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ) (fun p => heightPart p) q :=
    (heightPart.contDiff.contMDiff q).mdifferentiableAt (n := ∞) (by simp)
  show mfderiv 𝓘(ℝ, ℝ × ℂ) thickeningModel
    (fun p => (b.toFun (planePart p), heightPart p)) q v = _
  rw [mfderiv_prodMk h₁ h₂]
  refine Prod.ext ?_ ?_
  · show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 2) (b.toFun ∘ ⇑planePart) q v = _
    rw [mfderiv_comp q ((b.contMDiff _).mdifferentiableAt (by simp))
      planePart.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, planePart.fderiv]
    rfl
  · show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ) (⇑heightPart) q v = _
    rw [mfderiv_eq_fderiv, heightPart.fderiv]
    rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A framed point over the band is vertical upwards exactly when its vector in the coordinates is
a positive multiple of `(0, i)`. -/
lemma vertical_point_iff (q w : ℝ × ℂ) :
    (∃ c > (0 : ℝ), (b.point (q, w)).vector = (0, c)) ↔ w.1 = 0 ∧ w.2.re = 0 ∧ 0 < w.2.im := by
  have hv : (b.point (q, w)).vector =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b.toFun (planePart q) (planePart w), w.2.im) :=
    b.mfderiv_thick_apply q w
  rw [hv]
  constructor
  · rintro ⟨c, hc, he⟩
    have h0 : planePart w = 0 := (b.bijective_mfderiv (planePart q)).1
      ((congrArg Prod.fst he).trans (map_zero _).symm)
    have him : w.2.im = c := congrArg Prod.snd he
    exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0, him ▸ hc⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨w.2.im, h₃, Prod.ext ?_ rfl⟩
    rw [show planePart w = 0 from Prod.ext h₁ h₂]
    exact map_zero _

end LevelBand

end Canon.Skein
