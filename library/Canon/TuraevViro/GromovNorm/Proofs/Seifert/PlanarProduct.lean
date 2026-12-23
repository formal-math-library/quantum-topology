/-
Planar pieces times the circle do not grow.
-/
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.PlanarType
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Cut
import Canon.TuraevViro.GromovNorm.Proofs.Basic.TubesRate
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.PlanarProduct.Cores
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.PlanarProduct.MeridianSum
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.PlanarProduct.SolidTorus

/-!
# Planar pieces times the circle

The product of a disc with holes and the circle is the exterior in the 3-sphere of a great circle
and parallel fibres linking it.  Each fibre is a meridian of the great circle in a tube missing the
fibres nearer the origin, so it changes the sums of squared values by a polynomial factor, and by
induction from the solid torus the product does not grow.

## Main results

* `TuraevViro.upperGrowthRate_le_zero_of_isOfType_prod_circle`
-/

noncomputable section

open Set Function Metric Topology
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace TuraevViro.PlanarProduct

variable {N : ℕ}

/-- An orientation of the sphere for which the inner tube is positive. -/
theorem exists_orientation_innerTube {R : ℝ} (hR : 0 < R) :
    ∃ o : Canon.ManifoldOrientation (𝓡 3) SphereThree,
      Canon.IsOrientationPreserving Canon.SolidTorus.orientation o (innerTube R) := by
  have hl := isLocalDiffeomorph_innerTube hR
  have hb : ∀ x, Bijective (Canon.differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (innerTube R) x) :=
    fun x => Canon.bijective_differential (hl x) (by simp)
  have hall : ∀ o : Canon.ManifoldOrientation (𝓡 3) SphereThree,
      Canon.PreservesOrientationAt Canon.SolidTorus.orientation o (innerTube R) (1, 0) →
        Canon.IsOrientationPreserving Canon.SolidTorus.orientation o (innerTube R) := fun o h v =>
    Canon.PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hl.contMDiff y).of_le (by simp)) (fun y _ => hb y) (mem_univ _) h (mem_univ v)
  rcases Canon.preservesOrientationAt_or_neg (o := Canon.SolidTorus.orientation)
    (o' := Canon.orientedSphereThree.orientation) (hb (1, 0)) with h | h
  · exact ⟨_, hall _ h⟩
  · exact ⟨_, hall _ h⟩

/-- One more hole does not make the product grow. -/
theorem upperGrowthRate_piece_succ_le {n : ℕ} (hn : n + 1 ≤ N)
    (ih : ∀ T : GluedTetrahedra (↥(piece N n (Nat.le_of_succ_le hn)) × Circle),
      T.upperGrowthRate ≤ 0) (T : GluedTetrahedra (↥(piece N (n + 1) hn) × Circle)) :
    T.upperGrowthRate ≤ 0 := by
  set j : Fin N := ⟨n, hn⟩ with hj
  set R : ℝ := 3 * (N + 1) / ((n : ℝ) + 1 / 2) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨o, ho⟩ := exists_orientation_innerTube hR
  let X : Canon.ClosedOrientedManifold 3 := ⟨SphereThree, o⟩
  set τ : Fin (n + 2) → Circle × ℂ → SphereThree :=
    fun i => tubes N (Fin.castLE (Nat.succ_le_succ hn) i) with hτ
  obtain ⟨t, ht, him, hband⟩ := Canon.exists_isFramedLinkTubes_band_eq o (τ := τ)
    (fun i => isOpenEmbedding_tubes N _) (fun i => isLocalDiffeomorph_tubes N _)
    fun a b hab => disjoint_tubes N fun h => hab (Fin.castLE_injective _ h)
  have h' : Canon.IsFramedLinkTubes X.orientation (t ∘ Fin.castSuccEmb) :=
    Canon.IsFramedLinkTubes.comp_embedding (X := X) ht Fin.castSuccEmb
  obtain ⟨g⟩ := nonempty_homeomorph_exterior N (n + 1) hn
  obtain ⟨g'⟩ := nonempty_homeomorph_exterior N n (Nat.le_of_succ_le hn)
  have e : ↥(piece N (n + 1) hn) × Circle ≃ₜ ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ :=
    g.trans (Homeomorph.setCongr (congrArg compl (iUnion_congr fun i =>
      (him i fun x => x < 1).symm)))
  have e' : ↥(piece N n (Nat.le_of_succ_le hn)) × Circle ≃ₜ
      ↥(⋃ i, (t ∘ Fin.castSuccEmb) i '' {p | ‖p.2‖ < 1})ᶜ :=
    g'.trans (Homeomorph.setCongr (congrArg compl (iUnion_congr fun i =>
      (him i.castSucc fun x => x < 1).symm)))
  obtain ⟨T'⟩ : Nonempty (GluedTetrahedra (↥(piece N n (Nat.le_of_succ_le hn)) × Circle)) := by
    obtain ⟨hc, cs, hE, -⟩ := h'.exists_oriented_exterior
    obtain ⟨G⟩ := Canon.nonempty_gluedTriangulation
      ↥(⋃ i, (t ∘ Fin.castSuccEmb) i '' {p | ‖p.2‖ < 1})ᶜ
    exact GluedTetrahedra.nonempty_of_homeomorph _ (G.homeomorph.trans e'.symm)
  refine (T.upperGrowthRate_le_of_sum_le T' (X := X) ht h' e e' 3
    fun m a ha Φ C' C eC' eC hC' hC => ?_).trans (ih T')
  -- the fibres nearer the origin
  let mid : Fin n ↪ Fin (n + 2) := ⟨fun i => i.succ.castSucc, fun a b h =>
    Fin.succ_injective _ (Fin.castSucc_injective _ h)⟩
  obtain ⟨K, eK, hK, -⟩ :=
    (Canon.IsFramedLinkTubes.comp_embedding (X := X) ht mid).exists_straightCores
  have hcj : 1 < centre N j * R := by
    rw [centre, hRdef, hj, div_mul_div_cancel₀ (by positivity), one_lt_div (by positivity)]
    linarith
  obtain ⟨ρ, η, hρ, hη, hmer⟩ := exists_tangentMap_tubes_succ N j hR hcj
  have hKd : Disjoint K.image (range (innerTube R)) := by
    refine disjoint_left.2 fun x hx => ?_
    obtain ⟨i, u, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    obtain ⟨i, rfl⟩ := eK.surjective i
    have hx' : (K.band (eK i) u).proj =
        fibreTube (Circle.exp (2 * Real.pi * u),
          (centre N (Fin.castLE (Nat.le_of_succ_le hn) i) : ℂ)) := by
      refine (congrArg Bundle.TotalSpace.proj ((hK i u).trans (hband _ u))).trans ?_
      show fibreTube (_, fibrePoint N _ 0) = _
      rw [fibrePoint, Canon.squeeze_zero, mul_zero, add_zero]
      rfl
    show (K.band (eK i) u).proj ∉ range (innerTube R)
    rw [hx']
    refine fibre_notMem_range_innerTube N hR ?_ _
    rw [centre, hRdef, div_mul_div_cancel₀ (by positivity), div_lt_one (by positivity)]
    have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    rw [Fin.val_castLE]
    linarith
  refine (Canon.SkeinModule.sum_norm_sq_threadEach_meridian_le (X := X) ha Φ
    (isLocalDiffeomorph_innerTube hR).contMDiff (injective_innerTube hR) ho K eK hKd C C' eC eC'
    (fun i u => (hC' i u).trans (hC _ u).symm) (fun u => ?_) (fun i u => ?_) hρ hη
    fun u => ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (by omega : m ≤ 2 * m + 1)) 3) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · rw [hC 0 u, hband 0 u]
    exact tangentMap_tubes_zero N hR u
  · rw [hC _ u, hK i u]
    rfl
  · rw [hC _ u, hband _ u]
    exact hmer u

/-- The product of a planar piece and the circle does not grow. -/
theorem upperGrowthRate_piece_le (n : ℕ) (hn : n ≤ N)
    (T : GluedTetrahedra (↥(piece N n hn) × Circle)) : T.upperGrowthRate ≤ 0 := by
  induction n with
  | zero =>
    refine Assembly.upperGrowthRate_le_of_homeomorph
      ((Homeomorph.setCongr ?_).prodCongr (Homeomorph.refl Circle))
      upperGrowthRate_le_zero_solidTorus T
    simp [piece]
  | succ n ih => exact upperGrowthRate_piece_succ_le hn (ih (Nat.le_of_succ_le hn)) T

end TuraevViro.PlanarProduct

namespace TuraevViro

open PlanarProduct in
/-- **A planar piece times the circle does not grow.** -/
theorem upperGrowthRate_le_zero_of_isOfType_prod_circle {k : ℕ} {P Q : Type} [TopologicalSpace P]
    [TopologicalSpace Q] (hP : Surface.IsOfType P 0 (k + 1) 0) (e : Q ≃ₜ P × Circle) :
    ∀ T : GluedTetrahedra Q, T.upperGrowthRate ≤ 0 := by
  let φ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  set r : ℝ := width k / √2 with hr
  have hr0 : 0 < r := div_pos (width_pos k) (by positivity)
  have hrw : r ≤ width k := div_le_self (width_pos k).le (by rw [Real.one_le_sqrt]; norm_num)
  have hH := Surface.isOfType_closedBall_diff_balls (fun i => φ (centre k i : ℂ)) (fun _ => r)
    (fun _ => hr0) (fun i => closedBall_subset_ball' (by
      rw [dist_zero_right, LinearIsometryEquiv.norm_map, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [centre_sub_pos k i, width_pos k])]
      linarith [centre_add_lt k i]))
    fun i j hij => closedBall_disjoint_closedBall (by
      rw [LinearIsometryEquiv.dist_map, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      linarith [width_add_lt k hij])
  obtain ⟨f⟩ := Surface.nonempty_homeomorph_of_isOfType hH hP
  have he : ↥(piece k k le_rfl) ≃ₜ ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      ⋃ i, ball (φ (centre k i : ℂ)) r) :=
    φ.toHomeomorph.subtype fun z => by
      simp only [piece, Set.mem_sdiff, mem_iUnion, mem_ball, mem_closedBall]
      rw [← φ.dist_map z 0, map_zero]
      simp [φ.dist_map, Fin.castLE, hr]
  exact Assembly.upperGrowthRate_le_of_homeomorph
    (((he.trans f).prodCongr (Homeomorph.refl Circle)).trans e.symm)
    (upperGrowthRate_piece_le k le_rfl)

end TuraevViro

end
