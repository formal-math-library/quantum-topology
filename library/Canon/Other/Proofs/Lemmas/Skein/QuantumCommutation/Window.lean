import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.Smoothing
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.Pillow
import Canon.Other.Proofs.Lemmas.Skein.Torus.OneCrossing
import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Canon.Other.Proofs.Skein.VerticalFraming

/-!
# Windows at the vertices of the pillowcase grid

A small axis window at a vertex of the grid of multiples of `2π` is carried by a pillow map to a
positive cube in the thickened surface. A link framed by a vertical vector of length `1/8` that is
the model crossing in such a cube resolves there with the coefficients `A` and `A⁻¹`.
-/

noncomputable section

open Real Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon.QuantumCommutation

open Skein Skein.Torus

/-- The vertex `(2πk, 2πl)` of the grid. -/
def gridVertex (k l : ℤ) : ℝ × ℝ := (k * (2 * π), l * (2 * π))

/-- The points of the window at a vertex are apart from the removed points. -/
lemma mem_pillowDomain_of_near {k : ℤ} {v : ℝ × ℝ} (h₁ : |v.1 - k * (2 * π)| < π) :
    v ∈ pillowDomain := by
  rw [mem_pillowDomain_iff]
  rintro m n ⟨hm, -⟩
  obtain ⟨a, b⟩ := abs_lt.1 h₁
  rw [hm] at a b
  have ha : ((2 * k - 2 : ℤ) : ℝ) < (2 * m : ℤ) := by push_cast; nlinarith [Real.pi_pos]
  have hb : ((2 * m : ℤ) : ℝ) < (2 * k : ℤ) := by push_cast; nlinarith [Real.pi_pos]
  have ha' : 2 * k - 2 < 2 * m := by exact_mod_cast ha
  have hb' : 2 * m < 2 * k := by exact_mod_cast hb
  omega

/-- Near a vertex the pillowcase has no identifications. -/
lemma eq_of_pillowRel_near {k l : ℤ} {v w : ℝ × ℝ} (hv₁ : |v.1 - k * (2 * π)| < 1)
    (hv₂ : |v.2 - l * (2 * π)| < 1) (hw₁ : |w.1 - k * (2 * π)| < 1)
    (hw₂ : |w.2 - l * (2 * π)| < 1) (h : PillowRel v w) : v = w := by
  have hπ := Real.pi_gt_three
  obtain ⟨m, n, ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := h
  · have hm : m = 0 := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 4 * π)
      (by rw [abs_lt] at *; constructor <;> linarith)
    have hn : n = 0 := eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 4 * π)
      (by rw [abs_lt] at *; constructor <;> linarith)
    subst hm hn
    exact Prod.ext (by simpa using e₁) (by simpa using e₂)
  · have h0 : (1 - 2 * k + 2 * m : ℤ) = 0 := by
      refine eq_zero_of_abs_mul_lt (by positivity : (0 : ℝ) < 2 * π) ?_
      push_cast
      rw [abs_lt] at *
      constructor <;> linarith
    omega

lemma axisWindow_angles_gridVertex_near (k l : ℤ) {x y : ℝ} (hx : |x| < 3) (hy : |y| < 3) :
    |((axisWindow (gridVertex k l)).angles x y).1 - k * (2 * π)| < 1 ∧
      |((axisWindow (gridVertex k l)).angles x y).2 - l * (2 * π)| < 1 := by
  constructor <;>
    simp [axisWindow_angles, gridVertex, modelScale, abs_mul] <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {P : ℝ × ℝ → F}

/-- The cube over the window at a vertex, moved into the thickened surface. -/
def gridCube (P : ℝ × ℝ → F) (k l : ℤ) (p : EuclideanSpace ℝ (Fin 3)) : F × openUnitInterval :=
  Prod.map P id ((axisWindow (gridVertex k l)).planeMap p)

omit [TopologicalSpace F] in
/-- On the model cube the grid cube is the pillow map at the height `1/2 + z/8`. -/
lemma gridCube_apply {k l : ℤ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    gridCube P k l p =
      (P (k * (2 * π) + p 0 * modelScale, l * (2 * π) + p 1 * modelScale),
        toHeight (Window.height (p 2))) := by
  simp [gridCube, Window.planeMap, Window.mem_box_squash hp, axisWindow_angles, gridVertex]

namespace IsPillowMap

/-- Two points over the window at a vertex with the same image are equal. -/
lemma eq_of_eq_near (hP : IsPillowMap o P) {k l : ℤ} {v w : ℝ × ℝ}
    (hv₁ : |v.1 - k * (2 * π)| < 1) (hv₂ : |v.2 - l * (2 * π)| < 1)
    (hw₁ : |w.1 - k * (2 * π)| < 1) (hw₂ : |w.2 - l * (2 * π)| < 1) (h : P v = P w) : v = w :=
  eq_of_pillowRel_near hv₁ hv₂ hw₁ hw₂ ((hP.eq_iff _
    (mem_pillowDomain_of_near (k := k) (hv₁.trans (by linarith [Real.pi_gt_three]))) _
    (mem_pillowDomain_of_near (k := k) (hw₁.trans (by linarith [Real.pi_gt_three])))).1 h)

lemma planeMap_mem (k l : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    ((axisWindow (gridVertex k l)).planeMap p).1 ∈ pillowDomain :=
  mem_pillowDomain_of_near (k := k)
    ((axisWindow_angles_gridVertex_near k l (squash_abs_lt _) (squash_abs_lt _)).1.trans
      (by linarith [Real.pi_gt_three]))

/-- The grid cubes are positive embeddings. -/
theorem isPositiveEmbedding_gridCube (hP : IsPillowMap o P) (hE : finrank ℝ E = 2) (k l : ℤ) :
    IsPositiveEmbedding (thickeningOrientation o) (gridCube P k l) := by
  set w := axisWindow (gridVertex k l)
  have h3 : finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by simp
  have h3' : finrank ℝ (E × ℝ) = 3 := by simp [hE]
  have hmem := planeMap_mem k l
  have hsmP : ∀ p, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      (Prod.map P (id : openUnitInterval → openUnitInterval)) (w.planeMap p) := fun p =>
    (hP.smooth.contMDiffAt (isOpen_pillowDomain.mem_nhds (hmem p))).prodMap' contMDiffAt_id
  have hsm : ContMDiff (𝓡 3) (I.prod 𝓘(ℝ)) ∞ (gridCube P k l) := fun p =>
    (hsmP p).comp p (w.contMDiff_planeMap p)
  have hpos : ∀ p, PreservesOrientationAt (thickeningOrientation planeManifoldOrientation)
      (thickeningOrientation o) (Prod.map P id) (w.planeMap p) := fun p =>
    (hP.positive _ (hmem p)).prodMap (preservesOrientationAt_id _)
      (hP.mdifferentiableAt (hmem p)) mdifferentiableAt_id
  have hd : ∀ p, differential (𝓡 3) (I.prod 𝓘(ℝ)) (gridCube P k l) p =
      (differential (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map P id) (w.planeMap p)).comp
        (differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) w.planeMap p) := fun p =>
    differential_comp ((hsmP p).mdifferentiableAt (by simp))
      (w.contMDiff_planeMap.mdifferentiableAt (by simp))
  have hframe : ∀ p, IsPositiveFrame ((thickeningOrientation o).orient (gridCube P k l p))
      fun i => differential (𝓡 3) (I.prod 𝓘(ℝ)) (gridCube P k l) p
        (EuclideanSpace.single (Fin.cast h3' i) (1 : ℝ)) := fun p => by
    obtain ⟨_, hA⟩ := hpos p
    rw [hd]
    exact (hA _).1 (w.isPositiveFrame_planeMap p h3)
  have hinj : Injective (gridCube P k l) := by
    intro p q hpq
    obtain ⟨a₁, a₂⟩ := axisWindow_angles_gridVertex_near k l (squash_abs_lt (p 0))
      (squash_abs_lt (p 1))
    obtain ⟨b₁, b₂⟩ := axisWindow_angles_gridVertex_near k l (squash_abs_lt (q 0))
      (squash_abs_lt (q 1))
    have h₁ := hP.eq_of_eq_near a₁ a₂ b₁ b₂ (congrArg Prod.fst hpq)
    refine w.chart_injective ?_
    show angleCover (w.planeMap p) = angleCover (w.planeMap q)
    exact congrArg angleCover (Prod.ext h₁ (congrArg
      (fun x : F × openUnitInterval => x.2) hpq))
  refine ⟨.of_continuous_injective_isOpenMap hsm.continuous hinj
    (isOpenMap_of_bijective_mfderiv (hsm.of_le (by simp)) fun p => ?_), hsm, h3', hframe⟩
  show Bijective (differential (𝓡 3) (I.prod 𝓘(ℝ)) (gridCube P k l) p)
  rw [hd]
  refine (hpos p).bijective.comp ?_
  set D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (ℝ × ℝ) × ℝ :=
    (differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) w.planeMap p).toLinearMap
  have hD : Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) w.planeMap p v = 0 := hv
    rw [w.differential_planeMap] at hv'
    simp only [w, axisWindow, modelScale, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hv'
    obtain ⟨⟨e₁, e₂⟩, e₃⟩ := hv'
    ext i
    fin_cases i
    · simpa [(deriv_squash_pos (p 0)).ne'] using e₁
    · simpa [(deriv_squash_pos (p 1)).ne'] using e₂
    · simpa [(deriv_squash_pos (p 2)).ne'] using e₃
  exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) (by simp)).1 hD⟩

/-- The vertical vector of a grid cube has length `1/8`. -/
theorem mfderiv_gridCube_vertical (hP : IsPillowMap o P) (k l : ℤ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ modelBox) :
    mfderiv (𝓡 3) (I.prod 𝓘(ℝ)) (gridCube P k l) p vertical = ((0, 1 / 8) : E × ℝ) := by
  set w := axisWindow (gridVertex k l)
  have hPd := hP.mdifferentiableAt (planeMap_mem k l p)
  have hid : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (id : openUnitInterval → openUnitInterval)
      (w.planeMap p).2 := mdifferentiableAt_id
  have hc := mfderiv_comp_apply (g := Prod.map P (id : openUnitInterval → openUnitInterval))
    (f := w.planeMap) p ((hPd.prodMap' hid))
    (w.contMDiff_planeMap.mdifferentiableAt (by simp)) vertical
  refine hc.trans ?_
  rw [(hPd.hasMFDerivAt.prodMap hid.hasMFDerivAt).mfderiv]
  show (_, _) = _
  have hv : differential (𝓡 3) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) w.planeMap p vertical =
      ((0, 1 / 8) : (ℝ × ℝ) × ℝ) := by
    rw [w.differential_planeMap]
    simp [vertical, deriv_squash_eq_one (hp 2)]
  refine Prod.ext ?_ ?_
  · exact (congrArg (fun x : (ℝ × ℝ) × ℝ => mfderiv 𝓘(ℝ, ℝ × ℝ) I P (w.planeMap p).1 x.1) hv).trans
      (map_zero _)
  · show mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : openUnitInterval → openUnitInterval) _ _ = (1 / 8 : ℝ)
    rw [mfderiv_id]
    exact congrArg Prod.snd hv

end IsPillowMap

/-- The length of the vertical framing used in the windows. -/
def HasWindowFraming (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) : Prop :=
  ∀ i t, (L.band i t).2 = ((0, 1 / 8) : E × ℝ)

omit [FiniteDimensional ℝ E] in
lemma HasWindowFraming.isVerticallyFramed {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (h : HasWindowFraming L) : L.IsVerticallyFramed :=
  fun i t => ⟨1 / 8, by norm_num, h i t⟩

/-- Resolving a crossing in a grid cube. -/
theorem IsPillowMap.exists_resolution [T2Space F] (hP : IsPillowMap o P) (hE : finrank ℝ E = 2)
    (R : Type*)
    [CommRing R] (A : Rˣ) (k l : ℤ) {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hL : HasWindowFraming L)
    (hmodel : L.image ∩ gridCube P k l '' modelBox =
      gridCube P k l '' (crossingModel ∩ modelBox)) :
    ∃ LA LB : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      SkeinAlgebra.mk o R A L =
          (A : R) • SkeinAlgebra.mk o R A LA + (↑A⁻¹ : R) • SkeinAlgebra.mk o R A LB ∧
      (HasWindowFraming LA ∧ LA.image = (L.image \ gridCube P k l '' modelBox) ∪
        gridCube P k l '' (smoothingModelA ∩ modelBox)) ∧
      (HasWindowFraming LB ∧ LB.image = (L.image \ gridCube P k l '' modelBox) ∪
        gridCube P k l '' (smoothingModelB ∩ modelBox)) := by
  set φ := gridCube P k l
  have hφ := hP.isPositiveEmbedding_gridCube hE k l
  set K := L.support \ TotalSpace.proj ⁻¹' (φ '' modelBox)
  have hpiece : ∀ p ∈ modelBox, ∀ z : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      z.proj = φ p → z.2 = ((0, 1 / 8) : E × ℝ) →
      tangentMap (𝓡 3) (I.prod 𝓘(ℝ)) φ ⟨p, vertical⟩ = z := fun p hp z h₁ h₂ =>
    TotalSpace.ext h₁.symm (heq_of_eq ((hP.mfderiv_gridCube_vertical k l hp).trans h₂.symm))
  have hfr : ∀ z ∈ L.support, z.2 = ((0, 1 / 8) : E × ℝ) := fun z hz => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz |>.imp fun i hi => hi
    exact hL i t
  have hag : AgreesWith φ K crossingModel L := by
    refine ⟨Set.disjoint_left.2 fun x ⟨z, hz, e⟩ hx => hz.2 (show z.proj ∈ _ from e ▸ hx),
      Subset.antisymm (fun z hz => ?_) (union_subset sdiff_subset ?_)⟩
    · by_cases hb : z.proj ∈ φ '' modelBox
      · obtain ⟨p, hp, e⟩ := hmodel.subset ⟨⟨z, hz, rfl⟩, hb⟩
        exact .inr ⟨p, hp, hpiece p hp.2 z e.symm (hfr z hz)⟩
      · exact .inl ⟨hz, hb⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨⟨z, hz, e⟩, -⟩ := hmodel.symm.subset (mem_image_of_mem φ hp)
      exact mem_of_eq_of_mem (hpiece p hp.2 z e (hfr z hz)) hz
  obtain ⟨LA, LB, hA, hB⟩ := exists_kauffmanTriple hφ hag
  have hres : ∀ {S} {L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)},
      AgreesWith φ K S L' → HasWindowFraming L' ∧
        L'.image = (L.image \ φ '' modelBox) ∪ φ '' (S ∩ modelBox) := fun {S L'} h' => by
    refine ⟨fun i t => ?_, ?_⟩
    · rcases h'.2.subset (mem_iUnion.2 ⟨i, t, rfl⟩ : L'.band i t ∈ L'.support) with hz | hz
      · exact hfr _ hz.1
      · obtain ⟨p, hp, e⟩ := hz
        rw [← e]
        exact hP.mfderiv_gridCube_vertical k l hp.2
    · rw [FramedLink.image, h'.2, image_union, localPiece, image_image]
      congr 1
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz.1, rfl⟩, hz.2⟩
      · rintro ⟨⟨z, hz, rfl⟩, hx⟩; exact ⟨z, ⟨hz, hx⟩, rfl⟩
  exact ⟨LA, LB, SkeinModule.mk_kauffmanTriple ⟨φ, K, hφ, hag, hA, hB⟩, hres hA, hres hB⟩

end Canon.QuantumCommutation
