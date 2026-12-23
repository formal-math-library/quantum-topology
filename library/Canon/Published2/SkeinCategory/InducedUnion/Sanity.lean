import Canon.Lemmas.RibbonGraph.Surface.Induced
import Canon.Published2.SkeinCategory.InducedUnion

/-!
# Tests of the functors induced by embeddings of disjoint unions

The values on objects and on diagrams, linearity in each variable, and uniqueness; one surface; two
half planes.
-/

namespace Published2.SkeinCategory.InducedUnionSanity

open CategoryTheory TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] [T2Space N]

section Values

variable {n : ℕ} {M : Fin n → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (ℝ × ℝ) (M i)] [∀ i, IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (M i)]
  [∀ i, IsOrientedAtlas (M i)] {f : ∀ i, M i → N} {U : ∀ i, Opens (M i)} {V : Opens N}
  {W : Fin n → Opens N} {hW : ∀ i, W i ≤ V}
  {hdisj : Pairwise fun i j => Disjoint (W i : Set N) (W j)} {hf : ∀ i, ∀ p ∈ U i, f i p ∈ W i}
  (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (f i))
  (hinj : ∀ i, Function.Injective (f i))
  (hdet : ∀ i, ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f i) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)

include hsm in
/-- The functor unites the images of the objects. -/
theorem pts_obj (X : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (U i) C) :
    (SkeinCat.boundary k θ ((inducedUnion k θ f hW hdisj hf (fun i => (hinj i).injOn)
        fun i p _ => hdet i p).obj fun i => SkeinCat.obj k θ (X i))).pts =
      ⋃ i, (fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f i) a.1, a.2)) '' (X i).pts := by
  refine Set.iUnion_congr fun i => ?_
  exact congrArg (fun P => (SkeinCat.boundary k θ P).pts)
    (SkeinCat.induced_obj k θ (f i) (hsm i) (hinj i) (hdet i) (hf i) (X i))

include hsm in
/-- The functor unites the images of diagrams. -/
theorem map_homMk {X Y : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (U i) C}
    (T : ∀ i, SurfaceDiagram (U i) (X i) (Y i)) {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
    (D : SurfaceDiagram V A B) (hD : D.figure = ⨆ i, (T i).figure.image (f i))
    (hA : A.pts = ⋃ i, (fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f i) a.1, a.2)) ''
      (X i).pts)
    (hB : B.pts = ⋃ i, (fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f i) a.1, a.2)) ''
      (Y i).pts) :
    HEq ((inducedUnion k θ f hW hdisj hf (fun i => (hinj i).injOn) fun i p _ => hdet i p).map
      (fun i => SkeinCat.homMk k θ (T i) :
        (fun i => SkeinCat.obj k θ (X i)) ⟶ fun i => SkeinCat.obj k θ (Y i)))
      (SkeinCat.homMk k θ D) := by
  have ho := fun (X : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (U i) C) => funext fun i =>
    SkeinCat.induced_obj k θ (f i) (hsm i) (hinj i) (hdet i) (hf i) (X i)
  obtain rfl : A = SurfaceBoundary.juxtaposeFamily hW hdisj fun i => (X i).map (f i) (W i) (hf i)
      (hinj i).injOn fun p _ => injective_of_det_pos (hdet i p) := SurfaceBoundary.ext_pts hA
  obtain rfl : B = SurfaceBoundary.juxtaposeFamily hW hdisj fun i => (Y i).map (f i) (W i) (hf i)
      (hinj i).injOn fun p _ => injective_of_det_pos (hdet i p) := SurfaceBoundary.ext_pts hB
  refine (SkeinCat.map_heq _ (ho X) (ho Y) (Function.hfunext rfl fun i j h => ?_)).trans
    (heq_of_eq (SkeinCat.juxtaposeFamily_map_homMk k θ hW hdisj
      (fun i => (T i).map (f i) (W i) (hsm i) (hf i) (hinj i).injOn fun p _ => hdet i p) ?_))
  · obtain rfl := eq_of_heq h
    exact SkeinCat.induced_map_homMk k θ (f i) (hsm i) (hinj i) (hdet i) (hf i) (T i)
  · rw [hD]
    exact iSup_congr fun i => ((T i).figure_map (f i) (W i) (hsm i) (hf i) (hinj i).injOn _).symm

include hsm in
/-- The functor is linear in each variable. -/
theorem isSlotwiseLinear : (inducedUnion k θ f hW hdisj hf (fun i => (hinj i).injOn)
    fun i p _ => hdet i p).IsSlotwiseLinear k := by
  have h := SkeinCat.isMultilinear_juxtaposeFamily k θ hW hdisj
  have e : ∀ {P Q : ∀ i, SkeinCat k θ (U i)} (F : P ⟶ Q) (j : Fin n) (g : P j ⟶ Q j),
      (Functor.pi fun i => SkeinCat.induced k θ (f i) (hf i) (hinj i).injOn fun p _ =>
        hdet i p).map (Function.update F j g) = Function.update ((Functor.pi fun i =>
          SkeinCat.induced k θ (f i) (hf i) (hinj i).injOn fun p _ => hdet i p).map F) j
        ((SkeinCat.induced k θ (f j) (hf j) (hinj j).injOn fun p _ => hdet j p).map g) :=
    fun F j g => funext (Function.apply_update (fun i => (SkeinCat.induced k θ (f i) (hf i)
      (hinj i).injOn fun p _ => hdet i p).map) F j g)
  refine ⟨fun {P Q} F j g g' => ?_, fun {P Q} F j a g => ?_⟩
  · simp only [inducedUnion, Functor.comp_map, e]
    rw [SkeinCat.induced_map_add k θ (f j) (hsm j) (hinj j) (hdet j)]
    exact h.map_update_add _ j _ _
  · simp only [inducedUnion, Functor.comp_map, e]
    rw [SkeinCat.induced_map_smul k θ (f j) (hsm j) (hinj j) (hdet j)]
    exact h.map_update_smul _ j _ _

end Values

omit [T2Space N] in
/-- Functors of several variables that are linear in each of them and agree on objects and on
diagrams are equal. -/
theorem functor_ext {n : ℕ} {W : Fin n → Opens N} {D : Type*} [Category D] [Preadditive D]
    [Linear k D] {G G' : (∀ i, SkeinCat k θ (W i)) ⥤ D} (hG : G.IsSlotwiseLinear k)
    (hG' : G'.IsSlotwiseLinear k) (hobj : ∀ P, G.obj P = G'.obj P)
    (hmap : ∀ {P Q : ∀ i, SkeinCat k θ (W i)} (T : ∀ i, SurfaceDiagram (W i)
      (SkeinCat.boundary k θ (P i)) (SkeinCat.boundary k θ (Q i))),
      HEq (G.map (fun i => SkeinCat.homMk k θ (T i) : P ⟶ Q))
        (G'.map (fun i => SkeinCat.homMk k θ (T i) : P ⟶ Q))) : G = G' := by
  refine CategoryTheory.Functor.ext hobj fun P Q f => ?_
  refine SkeinCat.pi_hom_induction k θ (N := fun {P Q} f => G.map f =
    eqToHom (hobj P) ≫ G'.map f ≫ eqToHom (hobj Q).symm) (fun T => ?_) (fun f g hf hg => ?_)
    (fun f j => ?_) (fun f j g g' hg hg' => ?_) (fun f j a g hg => ?_) f
  · exact (conj_eqToHom_iff_heq _ _ (hobj _) (hobj _)).2 (hmap T)
  · rw [Functor.map_comp, Functor.map_comp, hf, hg]
    simp
  · rw [hG.map_update_zero, hG'.map_update_zero]
    simp
  · rw [hG.map_update_add, hG'.map_update_add, hg, hg']
    simp
  · rw [hG.map_update_smul, hG'.map_update_smul, hg]
    simp

section Unique

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {f : Fin n → M → N} {U : Fin n → Opens M}
  {V : Opens N} {W : Fin n → Opens N} {hW : ∀ i, W i ≤ V}
  {hdisj : Pairwise fun i j => Disjoint (W i : Set N) (W j)} {hf : ∀ i, ∀ p ∈ U i, f i p ∈ W i}
  (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (f i))
  (hinj : ∀ i, Function.Injective (f i))
  (hdet : ∀ i, ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f i) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)

include hsm in
/-- The functor is the only one that is linear in each variable and unites the images. -/
theorem eq_inducedUnion {F : (∀ i, SkeinCat k θ (U i)) ⥤ SkeinCat k θ V}
    (hF : F.IsSlotwiseLinear k)
    (hobj : ∀ X : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (U i) C,
      (SkeinCat.boundary k θ (F.obj fun i => SkeinCat.obj k θ (X i))).pts =
        ⋃ i, (fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f i) a.1, a.2)) '' (X i).pts)
    (hmap : ∀ {X Y : ∀ i, SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (U i) C}
      (T : ∀ i, SurfaceDiagram (U i) (X i) (Y i)) {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
      (D : SurfaceDiagram V A B), D.figure = ⨆ i, (T i).figure.image (f i) →
      A.pts = ⋃ i, (fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f i) a.1, a.2)) '' (X i).pts →
      B.pts = ⋃ i, (fun a => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f i) a.1, a.2)) '' (Y i).pts →
      HEq (F.map (fun i => SkeinCat.homMk k θ (T i) :
        (fun i => SkeinCat.obj k θ (X i)) ⟶ fun i => SkeinCat.obj k θ (Y i)))
        (SkeinCat.homMk k θ D)) :
    F = inducedUnion k θ f hW hdisj hf (fun i => (hinj i).injOn) fun i p _ => hdet i p := by
  refine functor_ext k θ hF (isSlotwiseLinear k θ hsm hinj hdet) (fun P => ?_) fun {P Q} T => ?_
  · exact congrArg (SkeinCat.obj k θ) (SurfaceBoundary.ext_pts
      ((hobj fun i => SkeinCat.boundary k θ (P i)).trans
        (pts_obj (hW := hW) (hdisj := hdisj) (hf := hf) k θ hsm hinj hdet fun i =>
          SkeinCat.boundary k θ (P i)).symm))
  · obtain ⟨D, hD⟩ := SurfaceDiagram.exists_figure_iSup hW hdisj fun i =>
      (T i).map (f i) (W i) (hsm i) (hf i) (hinj i).injOn fun p _ => hdet i p
    have hD' : D.figure = ⨆ i, (T i).figure.image (f i) := hD.trans
      (iSup_congr fun i => (T i).figure_map (f i) (W i) (hsm i) (hf i) (hinj i).injOn _)
    exact (hmap T D hD' rfl rfl).trans (map_homMk k θ hsm hinj hdet T D hD' rfl rfl).symm

end Unique

/-- For one surface it is the functor induced by the embedding. -/
theorem inducedUnion_one {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {f : M → N} {U : Opens M} {V : Opens N}
    (hf : ∀ p ∈ U, f p ∈ V) (hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f)
    (hinj : Function.Injective f)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    inducedUnion k θ (fun _ : Fin 1 => f) (U := fun _ => U) (W := fun _ => V) (fun _ => le_rfl)
        (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => hf) (fun _ => hinj.injOn)
        (fun _ p _ => hdet p) =
      Pi.eval (fun _ : Fin 1 => SkeinCat k θ U) 0 ⋙
        SkeinCat.induced k θ f hf hinj.injOn fun p _ => hdet p := by
  refine (eq_inducedUnion k θ (fun _ => hsm) (fun _ => hinj) (fun _ => hdet) ⟨?_, ?_⟩ ?_ ?_).symm
  · intro P Q F j g g'
    obtain rfl := Subsingleton.elim j 0
    rw [Functor.comp_map, Functor.comp_map, Functor.comp_map, Pi.eval_map, Pi.eval_map, Pi.eval_map,
      Function.update_self, Function.update_self, Function.update_self]
    exact SkeinCat.induced_map_add k θ f hsm hinj hdet hf g g'
  · intro P Q F j a g
    obtain rfl := Subsingleton.elim j 0
    rw [Functor.comp_map, Functor.comp_map, Pi.eval_map, Pi.eval_map, Function.update_self,
      Function.update_self]
    exact SkeinCat.induced_map_smul k θ f hsm hinj hdet hf a g
  · intro X
    refine (congrArg (fun P => (SkeinCat.boundary k θ P).pts)
      (SkeinCat.induced_obj k θ f hsm hinj hdet hf (X 0))).trans ?_
    rw [← Set.iSup_eq_iUnion, iSup_unique]
    rfl
  · intro X Y T A B D hD hA hB
    obtain rfl : A = (X 0).map f V hf hinj.injOn fun p _ => injective_of_det_pos (hdet p) :=
      SurfaceBoundary.ext_pts (hA.trans (iSup_unique _))
    obtain rfl : B = (Y 0).map f V hf hinj.injOn fun p _ => injective_of_det_pos (hdet p) :=
      SurfaceBoundary.ext_pts (hB.trans (iSup_unique _))
    exact (SkeinCat.induced_map_homMk k θ f hsm hinj hdet hf (T 0)).trans (heq_of_eq
      (SkeinCat.homMk_eq_of_figure_eq k θ ((hD.trans (iSup_unique _)).trans
        ((T 0).figure_map f V hsm hf hinj.injOn _).symm)))

section HalfPlanes

/-- The sign of the first coordinate in the right and in the left half plane. -/
def side : Fin 2 → ℝ := ![1, -1]

theorem side_mul_self (i : Fin 2) : side i * side i = 1 := by
  fin_cases i <;> simp [side]

/-- The plane as the right or the left half plane. -/
noncomputable def half (i : Fin 2) (p : ℝ × ℝ) : ℝ × ℝ :=
  (side i * Real.exp (side i * p.1), p.2)

/-- The right and the left half plane. -/
def halfPlane (i : Fin 2) : Opens (ℝ × ℝ) :=
  ⟨{p | 0 < side i * p.1}, isOpen_lt continuous_const (continuous_const.mul continuous_fst)⟩

theorem disjoint_halfPlane :
    Pairwise fun i j => Disjoint (halfPlane i : Set (ℝ × ℝ)) (halfPlane j) := by
  intro i j hij
  refine Set.disjoint_left.2 fun p hi hj => ?_
  have hi : 0 < side i * p.1 := hi
  have hj : 0 < side j * p.1 := hj
  fin_cases i <;> fin_cases j <;> simp [side] at hij hi hj <;> linarith

theorem half_mem (i : Fin 2) (p : ℝ × ℝ) : half i p ∈ halfPlane i := by
  change 0 < side i * (side i * Real.exp (side i * p.1))
  rw [← mul_assoc, side_mul_self, one_mul]
  exact Real.exp_pos _

theorem half_injective (i : Fin 2) : Function.Injective (half i) := by
  intro p q h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h0 : side i ≠ 0 := fun h => by simpa [h] using side_mul_self i
  exact Prod.ext (mul_left_cancel₀ h0 (Real.exp_injective (mul_left_cancel₀ h0 h1))) h2

theorem hasFDerivAt_half (i : Fin 2) (p : ℝ × ℝ) : HasFDerivAt (half i)
    ((Real.exp (side i * p.1) • ContinuousLinearMap.id ℝ ℝ).prodMap (.id ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 := (((h1.const_mul (side i)).exp).const_mul (side i)).prodMk (hasFDerivAt_snd (p := p))
  refine h2.congr_fderiv ?_
  have h3 := side_mul_self i
  ext
  · simp
    linear_combination (Real.exp (side i * p.1)) * h3
  all_goals simp

theorem det_half (i : Fin 2) (p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (half i) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  rw [mfderiv_eq_fderiv, (hasFDerivAt_half i p).fderiv]
  change 0 < LinearMap.det (LinearMap.prodMap
    (Real.exp (side i * p.1) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
  rw [LinearMap.det_prodMap]
  simp [Real.exp_pos]

theorem contMDiff_half (i : Fin 2) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (half i) := by
  have h : ContDiff ℝ ∞ (half i) := by
    unfold half
    fun_prop
  exact h.contMDiff

/-- **Two points side by side.** A point of colour `X` in the one plane and one of colour `Y` in the
other become a point of colour `X` in the right and one of colour `Y` in the left half plane. -/
theorem pts_half (h0 : ((1, 0) : ℝ × ℝ) ≠ 0) (X : Fin 2 → C) :
    (SkeinCat.boundary k θ ((inducedUnion k θ half (U := fun _ => ⊤) (V := ⊤) (W := halfPlane)
        (fun _ => le_top) disjoint_halfPlane (fun i p _ => half_mem i p)
        (fun i => (half_injective i).injOn) fun i p _ => det_half i p).obj fun i =>
          SkeinCat.obj k θ (SurfaceBoundary.single ⊤ ⟨(0, 0), ((1, 0) : ℝ × ℝ)⟩ trivial h0 (X i)
            true))).pts =
      {(⟨(1, 0), ((1, 0) : ℝ × ℝ)⟩, X 0, true), (⟨(-1, 0), ((1, 0) : ℝ × ℝ)⟩, X 1, true)} := by
  have e : ∀ i, tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (half i) ⟨(0, 0), ((1, 0) : ℝ × ℝ)⟩ =
      ⟨(side i, 0), ((1, 0) : ℝ × ℝ)⟩ := by
    intro i
    have h1 : half i (0, 0) = (side i, 0) := by simp [half]
    have h2 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (half i) (0, 0) : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0) =
        (1, 0) := by
      rw [mfderiv_eq_fderiv, (hasFDerivAt_half i _).fderiv]
      exact Prod.ext (show Real.exp (side i * 0) * 1 = 1 by simp) rfl
    exact Bundle.TotalSpace.ext h1 (heq_of_eq h2)
  rw [pts_obj k θ contMDiff_half half_injective det_half]
  ext a
  simp only [Set.mem_iUnion, Fin.exists_fin_two, SurfaceBoundary.single, Set.image_singleton, e]
  simp [side]

end HalfPlanes

end Published2.SkeinCategory.InducedUnionSanity
