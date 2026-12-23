import Canon.Other.Proofs.Lemmas.Skein.Slide.SolidShell
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.PantsIdentity
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.ShellDegree
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.TripleUnion

/-!
# Skeins in three tubes and between them

In a manifold with three disjoint tubes a skein of the part outside the thin tubes may stand beside
skeins of the thin tubes. If it consists of skeins of the collars, each collar joins its tube. So
the relation of the product of the circle and the twice-punctured disc, carried outside the thin
tubes, gives relations between the products of powers of the three cores.

## Main definitions

* `Canon.Skein.ThreeTubes.coreProduct`

## Main results

* `Canon.Skein.ThreeTubes.spectatorUnion_collarUnion`
* `Canon.Skein.ThreeTubes.exists_forall_le_mem_below`
-/

noncomputable section

open Set Function Polynomial TopologicalSpace
open Canon.SolidTorus (shell tube shearedCurve outerUnion)
open scoped Manifold ContDiff

namespace Canon.Skein

/-- The part of the solid torus outside the closed tube of radius one. -/
def outerSolid : Opens (Circle × ℂ) :=
  ⟨{x | 1 < ‖x.2‖}, isOpen_lt continuous_const (continuous_norm.comp continuous_snd)⟩

instance : Nonempty outerSolid := ⟨⟨(1, 2), show 1 < ‖(2 : ℂ)‖ by norm_num⟩⟩

/-- The orientation of the part of the solid torus outside the closed tube. -/
def outerOrientation : ManifoldOrientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) outerSolid :=
  SolidTorus.orientation.restrict outerSolid

/-- The lower half of the shell lies outside the closed tube of radius one. -/
lemma shell_lower_mem_outerSolid (p : Torus × openUnitInterval) :
    shell (lower (F := Torus) p) ∈ outerSolid := by
  show 1 < ‖(shell (lower (F := Torus) p)).2‖
  have h0 := p.2.2.1
  have h1 := p.2.2.2
  rw [SolidTorus.norm_shell_snd]
  simp only [lower, SolidTorus.shellRadius]
  rw [Real.lt_sqrt zero_le_one, one_pow, lt_div_iff₀ (by positivity)]
  linarith

/-- The thickened torus outside the closed tube of radius one. -/
def outerShell (p : Torus × openUnitInterval) : outerSolid :=
  ⟨shell (lower (F := Torus) p), shell_lower_mem_outerSolid p⟩

/-- The thickened torus goes smoothly outside the tube. -/
lemma contMDiff_outerShell :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ outerShell :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 SolidTorus.contMDiff_shell_lower

/-- The thickened torus goes injectively outside the tube. -/
lemma outerShell_injective : Injective outerShell := fun _ _ e =>
  (SolidTorus.shell_injective.comp lower_injective) (congrArg Subtype.val e)

/-- The thickened torus goes outside the tube preserving the orientation. -/
lemma isOrientationPreserving_outerShell :
    IsOrientationPreserving (thickeningOrientation Torus.orientation) outerOrientation
      outerShell :=
  IsOrientationPreserving.codRestrict SolidTorus.contMDiff_shell_lower
    SolidTorus.isOrientationPreserving_shell_lower _ _

/-- The thin tube is apart from the part outside the closed tube. -/
lemma disjoint_range_tube_outerSolid :
    Disjoint (range tube) (range (Subtype.val : outerSolid → Circle × ℂ)) :=
  disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ => lt_irrefl (1 : ℝ) <|
    (y.2 : 1 < ‖(y : Circle × ℂ).2‖).trans (hy ▸ hx ▸ SolidTorus.norm_tube_snd_lt_one x)

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- A skein of the thickened torus as one outside the closed tube. -/
def outerShellMap : SkeinAlgebra Torus.orientation R A →ₗ[R] SkeinModule outerOrientation R A :=
  SkeinModule.map R A contMDiff_outerShell outerShell_injective isOrientationPreserving_outerShell

/-- A skein of the thin tube beside one outside the closed tube. -/
def tubeJoin : SkeinModule SolidTorus.orientation R A →ₗ[R] SkeinModule outerOrientation R A →ₗ[R]
    SkeinModule SolidTorus.orientation R A :=
  SkeinModule.union₂ R A SolidTorus.contMDiff_tube SolidTorus.tube_injective
    SolidTorus.isOrientationPreserving_tube contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.isOrientationPreserving_restrict _ _) disjoint_range_tube_outerSolid

/-- The join of two links has their images as framed points. -/
lemma exists_tubeJoin_mk (C : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))
    (L : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) outerSolid) :
    ∃ W : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
      W.support = tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) tube '' C.support ∪
        tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (Subtype.val : outerSolid → Circle × ℂ) '' L.support ∧
      tubeJoin R A (SkeinModule.mk _ R A C) (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A W := by
  refine ⟨_, ?_, SkeinModule.union₂_mk SolidTorus.contMDiff_tube SolidTorus.tube_injective
    SolidTorus.isOrientationPreserving_tube contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.isOrientationPreserving_restrict _ _) disjoint_range_tube_outerSolid C L⟩
  rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map]

/-- Beside a skein of the thickened torus the join is the union with the lower shell. -/
lemma tubeJoin_outerMap (c : SkeinModule SolidTorus.orientation R A)
    (y : SkeinAlgebra Torus.orientation R A) :
    tubeJoin R A c (outerShellMap R A y) = outerUnion R A c y := by
  induction c using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk r C =>
  induction y using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r' L =>
  simp only [map_smul, LinearMap.smul_apply]
  congr 2
  obtain ⟨W, hW, eW⟩ := exists_tubeJoin_mk R A C (L.map contMDiff_outerShell outerShell_injective
    isOrientationPreserving_outerShell.injective_mfderiv)
  have e : outerShellMap R A (SkeinAlgebra.mk _ R A L) = _ :=
    SkeinModule.map_mk contMDiff_outerShell
    outerShell_injective isOrientationPreserving_outerShell L
  have e' : outerUnion R A (SkeinModule.mk _ R A C) (SkeinAlgebra.mk _ R A L) = _ :=
    SkeinModule.union₂_mk SolidTorus.contMDiff_tube SolidTorus.tube_injective
      SolidTorus.isOrientationPreserving_tube SolidTorus.contMDiff_shell_lower
      (SolidTorus.shell_injective.comp lower_injective)
      SolidTorus.isOrientationPreserving_shell_lower SolidTorus.disjoint_range_shell_lower C L
  refine ((congrArg (tubeJoin R A (SkeinModule.mk _ R A C)) e).trans eW).trans
    (Eq.trans ?_ e'.symm)
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  simp only [hW, FramedLink.support_union, FramedLink.support_map, image_image]
  congr 1
  refine image_congr' fun v => ?_
  rw [← tangentMap_comp_at v (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (contMDiff_outerShell.mdifferentiableAt (by simp))]
  rfl

/-- The skein of a polynomial in the core of the solid torus. -/
def coreSkeinOf : R[X] →ₗ[R] SkeinModule SolidTorus.orientation R A :=
  (LensSpace.shellMap R A).comp (aeval (shearedCurve (R := R) A 0 (1, 0))).toLinearMap

/-- A curve outside a polynomial in the core is a polynomial in the core. -/
lemma tubeJoin_coreSkeinOf (g : R[X]) (v : ℤ × ℤ) :
    tubeJoin R A (coreSkeinOf R A g) (outerShellMap R A (shearedCurve A 0 v)) =
      coreSkeinOf R A (ProductToSum.curveOperator A v g) := by
  rw [tubeJoin_outerMap, coreSkeinOf, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, ← SolidTorus.shellMap_mul]
  exact (SolidTorus.filling_shellMap 0).apply_aeval_mul v g

/-- An empty skein outside leaves a polynomial in the core. -/
lemma tubeJoin_coreSkeinOf_one (g : R[X]) :
    tubeJoin R A (coreSkeinOf R A g) (outerShellMap R A 1) = coreSkeinOf R A g := by
  rw [tubeJoin_outerMap, coreSkeinOf, LinearMap.comp_apply, ← SolidTorus.shellMap_mul, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Fin 3 → Circle × ℂ → M}
  (h : IsDisjointTriple SolidTorus.orientation o τ)

namespace ThreeTubes

/-- The union of the open thin tubes. -/
def thinRange : Opens M :=
  ⟨⋃ i, range (τ i ∘ tube), isOpen_iUnion fun i =>
    (isOpen_range_and_contMDiffOn_invFun ((h.smooth i).comp SolidTorus.contMDiff_tube)
      ((h.injective i).comp SolidTorus.tube_injective) fun x =>
        (KnotPolynomial.isOrientationPreserving_comp_tube (h.smooth i) (h.oriented i)
          x).bijective).1⟩

/-- The part outside the closed thin tubes. -/
def middle (τ : Fin 3 → Circle × ℂ → M) : Opens M :=
  ⟨(⋃ i, closure (range (τ i ∘ tube)))ᶜ,
    (isClosed_iUnion_of_finite fun _ => isClosed_closure).isOpen_compl⟩

omit [I.Boundaryless] in
include h in
/-- A point of a tube at a distance above one from the core is outside the closed thin tubes. -/
lemma apply_mem_middle (i : Fin 3) {x : Circle × ℂ} (hx : 1 < ‖x.2‖) : τ i x ∈ middle τ := by
  intro hm
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  obtain ⟨y, ⟨-, hy⟩, e⟩ :=
    KnotPolynomial.closure_range_comp_tube_subset (h.smooth j).continuous hj
  rcases eq_or_ne j i with rfl | hne
  · rw [h.injective j e, mem_closedBall_zero_iff] at hy
    linarith
  · exact disjoint_left.1 (h.disjoint hne) ⟨y, rfl⟩ ⟨x, e.symm⟩

/-- A thin tube in the union of the thin tubes. -/
def thinPiece (i : Fin 3) (x : Circle × ℂ) : thinRange h :=
  ⟨τ i (tube x), mem_iUnion.2 ⟨i, x, rfl⟩⟩

omit [T2Space M] in
/-- The thin tubes are a triple in their union. -/
lemma isDisjointTriple_thinPiece :
    IsDisjointTriple SolidTorus.orientation (o.restrict (thinRange h)) (thinPiece h) where
  smooth i := (ContMDiff.subtypeVal_comp_iff _ _).1 ((h.smooth i).comp SolidTorus.contMDiff_tube)
  injective i _ _ e := SolidTorus.tube_injective (h.injective i (congrArg Subtype.val e))
  oriented i := IsOrientationPreserving.codRestrict ((h.smooth i).comp SolidTorus.contMDiff_tube)
    (KnotPolynomial.isOrientationPreserving_comp_tube (h.smooth i) (h.oriented i)) _ _
  disjoint i j hij := disjoint_left.2 <| by
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact disjoint_left.1 (h.disjoint hij) ⟨tube x, rfl⟩ ⟨tube y, congrArg Subtype.val hy⟩

/-- The outer part of a tube among the part outside the closed thin tubes. -/
def outerPiece (i : Fin 3) (x : outerSolid) : middle τ := ⟨τ i x, apply_mem_middle h i x.2⟩

omit [I.Boundaryless] in
/-- The outer parts of the tubes are a triple outside the thin tubes. -/
lemma isDisjointTriple_outerPiece :
    IsDisjointTriple outerOrientation (o.restrict (middle τ)) (outerPiece h) where
  smooth i := (ContMDiff.subtypeVal_comp_iff _ _).1 ((h.smooth i).comp contMDiff_subtype_val)
  injective i _ _ e := Subtype.ext (h.injective i (congrArg Subtype.val e))
  oriented i := IsOrientationPreserving.codRestrict ((h.smooth i).comp contMDiff_subtype_val)
    ((h.oriented i).comp (ManifoldOrientation.isOrientationPreserving_restrict _ _)
      ((h.smooth i).mdifferentiable (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))) _ _
  disjoint i j hij := disjoint_left.2 <| by
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact disjoint_left.1 (h.disjoint hij) ⟨x, rfl⟩ ⟨y, congrArg Subtype.val hy⟩

omit [T2Space M] in
/-- The union of the thin tubes is apart from the part outside their closures. -/
lemma disjoint_thinRange_middle :
    Disjoint (range (Subtype.val : thinRange h → M)) (range (Subtype.val : middle τ → M)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨x, hx⟩, rfl⟩ ⟨⟨y, hy⟩, e⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  change y = x at e
  exact hy (mem_iUnion.2 ⟨i, subset_closure (show y ∈ range (τ i ∘ tube) from e ▸ hi)⟩)

/-- Skeins of the three thin tubes beside one outside them. -/
def spectatorUnion : SkeinModule SolidTorus.orientation R A →ₗ[R]
    SkeinModule SolidTorus.orientation R A →ₗ[R] SkeinModule SolidTorus.orientation R A →ₗ[R]
      SkeinModule (o.restrict (middle τ)) R A →ₗ[R] SkeinModule o R A :=
  ((isDisjointTriple_thinPiece h).tripleUnion R A).compr₂
    (LinearMap.llcomp R _ _ _ (SkeinModule.union₂ R A contMDiff_subtype_val Subtype.val_injective
      (o.isOrientationPreserving_restrict (thinRange h)) contMDiff_subtype_val
      Subtype.val_injective (o.isOrientationPreserving_restrict (middle τ))
      (disjoint_thinRange_middle h)))

/-- Skeins of the collars give one outside the thin tubes. -/
def collarUnion : SkeinModule outerOrientation R A →ₗ[R] SkeinModule outerOrientation R A →ₗ[R]
    SkeinModule outerOrientation R A →ₗ[R] SkeinModule (o.restrict (middle τ)) R A :=
  (isDisjointTriple_outerPiece h).tripleUnion R A

/-- Each collar joins its tube, for links. -/
lemma spectatorUnion_collarUnion_mk (C₀ C₁ C₂ : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))
    (L₀ L₁ L₂ : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) outerSolid) :
    spectatorUnion R A h (SkeinModule.mk _ R A C₀) (SkeinModule.mk _ R A C₁)
        (SkeinModule.mk _ R A C₂) (collarUnion R A h (SkeinModule.mk _ R A L₀)
          (SkeinModule.mk _ R A L₁) (SkeinModule.mk _ R A L₂)) =
      h.tripleUnion R A (tubeJoin R A (SkeinModule.mk _ R A C₀) (SkeinModule.mk _ R A L₀))
        (tubeJoin R A (SkeinModule.mk _ R A C₁) (SkeinModule.mk _ R A L₁))
        (tubeJoin R A (SkeinModule.mk _ R A C₂) (SkeinModule.mk _ R A L₂)) := by
  obtain ⟨U, hU, eU⟩ := (isDisjointTriple_thinPiece h).exists_tripleUnion_mk (R := R) (A := A)
    ![C₀, C₁, C₂]
  obtain ⟨V, hV, eV⟩ := (isDisjointTriple_outerPiece h).exists_tripleUnion_mk (R := R) (A := A)
    ![L₀, L₁, L₂]
  simp only [Matrix.cons_val] at eU eV
  choose W hW eW using exists_tubeJoin_mk R A
  simp only [spectatorUnion, collarUnion, LinearMap.compr₂_apply, LinearMap.llcomp_apply, eU, eV,
    eW]
  refine (SkeinModule.union₂_mk contMDiff_subtype_val Subtype.val_injective
    (o.isOrientationPreserving_restrict (thinRange h)) contMDiff_subtype_val Subtype.val_injective
    (o.isOrientationPreserving_restrict (middle τ)) (disjoint_thinRange_middle h) U V).trans
      (Eq.symm ?_)
  refine h.tripleUnion_mk ?_
  rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map, hU, hV,
    image_iUnion, image_iUnion, ← iUnion_union_distrib]
  refine iUnion_congr fun i => ?_
  have hv := fun (W : Opens M) v => (contMDiff_subtype_val (I := I) (U := W)).mdifferentiableAt
    (x := v) (n := ∞) (by simp)
  have e₁ : ∀ v, tangentMap I I (Subtype.val : thinRange h → M) (tangentMap _ I (thinPiece h i) v) =
      tangentMap _ I (τ i) (tangentMap _ _ tube v) := fun v => by
    rw [← tangentMap_comp_at v (hv _ _) (((isDisjointTriple_thinPiece h).smooth i).mdifferentiableAt
        (by simp)), ← tangentMap_comp_at v ((h.smooth i).mdifferentiableAt (by simp))
      (SolidTorus.contMDiff_tube.mdifferentiableAt (by simp))]
    rfl
  have e₂ : ∀ v, tangentMap I I (Subtype.val : middle τ → M) (tangentMap _ I (outerPiece h i) v) =
      tangentMap _ I (τ i) (tangentMap _ _ (Subtype.val : outerSolid → Circle × ℂ) v) := fun v => by
    rw [← tangentMap_comp_at v (hv _ _)
        (((isDisjointTriple_outerPiece h).smooth i).mdifferentiableAt (by simp)),
      ← tangentMap_comp_at v ((h.smooth i).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))]
    rfl
  rw [show ![W C₀ L₀, W C₁ L₁, W C₂ L₂] i = W (![C₀, C₁, C₂] i) (![L₀, L₁, L₂] i) by
    fin_cases i <;> rfl]
  simp only [hW, image_union, image_image]
  exact congrArg₂ (· ∪ ·) (image_congr' e₁) (image_congr' e₂)

/-- Each collar joins its tube. -/
theorem spectatorUnion_collarUnion
    (x₀ x₁ x₂ : SkeinModule SolidTorus.orientation R A)
    (z₀ z₁ z₂ : SkeinModule outerOrientation R A) :
    spectatorUnion R A h x₀ x₁ x₂ (collarUnion R A h z₀ z₁ z₂) =
      h.tripleUnion R A (tubeJoin R A x₀ z₀) (tubeJoin R A x₁ z₁) (tubeJoin R A x₂ z₂) := by
  induction x₀ using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk c₀ C₀ =>
  induction x₁ using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk c₁ C₁ =>
  induction x₂ using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk c₂ C₂ =>
  induction z₀ using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk d₀ L₀ =>
  induction z₁ using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk d₁ L₁ =>
  induction z₂ using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk d₂ L₂ =>
  simp only [map_smul, LinearMap.smul_apply, smul_smul, spectatorUnion_collarUnion_mk R A h]
  congr 1
  ring

/-- The products of polynomials in the three cores. -/
def coreProduct : R[X] →ₗ[R] R[X] →ₗ[R] R[X] →ₗ[R] SkeinModule o R A :=
  ((h.tripleUnion R A).compl₁₂ (coreSkeinOf R A) (coreSkeinOf R A)).compr₂
    (LinearMap.lcomp R (SkeinModule o R A) (coreSkeinOf R A))

/-- If the relation of the product of the circle and the twice-punctured disc is carried outside
the thin tubes with the inner loops to curves in the first two collars and the outer loop to one
in the third, large exponents of the third core reduce. -/
theorem exists_forall_le_mem_below
    (Φ : SkeinModule PantsCircle.orientation R A →ₗ[R] SkeinModule (o.restrict (middle τ)) R A)
    (v : Fin 3 → ℤ → ℤ × ℤ)
    (hLR : ∀ e : ℤ × ℤ, Φ (PantsCircle.sectionHom R A e
        (SkeinAlgebra.mk _ R A TwicePuncturedDisc.loopLeft.flatLift *
          SkeinAlgebra.mk _ R A TwicePuncturedDisc.loopRight.flatLift)) =
      collarUnion R A h (outerShellMap R A (shearedCurve A 0 (v 0 e.1)))
        (outerShellMap R A (shearedCurve A 0 (v 1 e.2))) (outerShellMap R A 1))
    (hO : ∀ e : ℤ × ℤ, Φ (PantsCircle.sectionHom R A e
        (SkeinAlgebra.mk _ R A TwicePuncturedDisc.loopOuter.flatLift)) =
      collarUnion R A h (outerShellMap R A 1) (outerShellMap R A 1)
        (outerShellMap R A (shearedCurve A 0 (v 2 (-(e.1 + e.2))))))
    {s : Fin 3 → ℕ} {t : Fin 3 → ℤ} (hv : ∀ i a, (v i a).1.natAbs = (s i * a - t i : ℤ).natAbs)
    {w : Fin 3 → ℕ} {P : ℕ} (hP : 0 < P) (hs : ∀ i, s i * w i = P)
    (he : ∑ i, t i * w i ≠ 0) :
    ∃ G, ∀ r : Fin 3 → ℕ, G ≤ r 2 → WeightReduction.monomialValue (coreProduct R A h) r ∈
      WeightReduction.below (coreProduct R A h) w (WeightReduction.weight w r) := by
  refine WeightReduction.exists_forall_le_mem_below (u := ![A, -A⁻¹, A⁻¹, -A])
    (op := fun i a => ProductToSum.curveOperator A (v i a)) (fun a b f g k => ?_)
    (fun i a => hv i a ▸ ProductToSum.raisesBy_curveOperator (v i a)) hP hs he
  have hrel := congrArg (fun x => spectatorUnion R A h (coreSkeinOf R A f) (coreSkeinOf R A g)
    (coreSkeinOf R A k) (Φ x)) (PantsCircle.sectionHom_relation R A (a, b))
  simp only [map_add, map_smul, hLR, hO, spectatorUnion_collarUnion, tubeJoin_coreSkeinOf,
    tubeJoin_coreSkeinOf_one, Prod.mk_add_mk] at hrel
  rw [show -(a + b + 2) = -(a + 1 + (b + 1)) by ring]
  simp only [coreProduct, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.lcomp_apply', LinearMap.comp_apply, Matrix.cons_val, Units.val_neg]
  linear_combination (norm := module) hrel

end ThreeTubes

end Canon.Skein

end
