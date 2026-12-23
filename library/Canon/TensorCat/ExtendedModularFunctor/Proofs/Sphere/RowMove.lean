/-
Morphisms of placed spheres acting on the balls of rows.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Move
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Roof
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.WordSphere

/-!
# Moves of the vectors of rows

An isomorphism of spheres with rows which is the end of a motion moves the vertical ribbons of
the first row to those of the second.  So a morphism of standard spheres which a motion with the
trace `k` realises between two placements follows the vector of a morphism into the first row by
the evaluation of `k`.

## Main results

* `BordismPresentation.ModularFunctor.cylinder_eq_map_of_surfaceIso`.
* `BordismPresentation.ModularFunctor.map_cylinderMor_rowVec`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function BordismB BordismB.ParametrizedSurface RibbonGraphB CategoryTheory
  MonoidalCategory
open DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C]

/-- Velocities of maps which are near a point the sphere points of maps to the plane, carried to
each other by a map of the sphere over a map of the plane. -/
theorem mfderiv_spherePoint_eq_of_comp_eq {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E → (ClosedOrientedManifold.sphere 2).carrier}
    {g : E → ℂ} {x : E} {L : E →L[ℝ] ℂ} {f' : E' → (ClosedOrientedManifold.sphere 2).carrier}
    {g' : E' → ℂ} {x' : E'} {L' : E' →L[ℝ] ℂ}
    {d : (ClosedOrientedManifold.sphere 2).carrier → (ClosedOrientedManifold.sphere 2).carrier}
    {ψ : ℂ → ℂ} (hf : f =ᶠ[𝓝 x] spherePoint ∘ g) (hg : HasFDerivAt g L x)
    (hf' : f' =ᶠ[𝓝 x'] spherePoint ∘ g') (hg' : HasFDerivAt g' L' x')
    (hd : d ∘ spherePoint = spherePoint ∘ ψ)
    (hdd : MDifferentiableAt (𝓡 2) (𝓡 2) d (spherePoint (g x)))
    (hψ : DifferentiableAt ℝ ψ (g x)) (hpt : ψ (g x) = g' x') {v : E} {v' : E'}
    (h : (mfderiv (𝓡 2) (𝓡 2) d (f x) (mfderiv 𝓘(ℝ, E) (𝓡 2) f x v) :
      EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, E') (𝓡 2) f' x' v') :
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) spherePoint (ψ (g x)) (fderiv ℝ ψ (g x) (L v)) :
      EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) spherePoint (ψ (g x)) (L' v') := by
  rw [mfderiv_apply_of_eventuallyEq_spherePoint hf hg rfl v, hf.self_of_nhds,
    mfderiv_apply_of_eventuallyEq_spherePoint hf' hg' hpt.symm v'] at h
  exact ((mfderiv_comp_apply (g x) hdd (contMDiff_spherePoint.mdifferentiable (by simp) _)
    (L v)).symm.trans (mfderiv_apply_of_eventuallyEq_spherePoint
      (Eventually.of_forall (congrFun hd)) hψ.hasFDerivAt rfl (L v))).symm.trans h

omit [Category.{v} C] in
/-- The end of a motion between two spheres with rows carries each framed point to one. -/
theorem apply_faceCoord_of_map_faceMark {B B' : Boundary C} (φ : PlaneMotion)
    {d : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    (hd : ∀ x, d x = φ.sphereDiffeo 1 x) (a : B.pts) (a' : B'.pts)
    (h : MarkedPoint.map d (faceMark B a) = faceMark B' a') :
    φ 1 (faceCoord a.1.1) = faceCoord a'.1.1 ∧
      fderiv ℝ (φ 1) (faceCoord a.1.1) (faceLin a.1.2.1) = faceLin a'.1.2.1 ∧
        a'.1.2.2 = a.1.2.2 := by
  have hev : ∀ {A : Boundary C} (c : A.pts), facePoint =ᶠ[𝓝 c.1.1] spherePoint ∘ faceCoord :=
    fun {A} c => eventually_of_mem
      ((isOpen_lt (continuous_norm.comp contDiff_faceCoord.continuous)
        continuous_const).mem_nhds (norm_faceCoord_lt (A.mem_openSquare c.1 c.2)))
      fun q hq => facePoint_eq_spherePoint hq.le
  have hpt : d (facePoint a.1.1) = facePoint a'.1.1 := congrArg MarkedPoint.pt h
  rw [(hev a).self_of_nhds, (hev a').self_of_nhds, hd] at hpt
  have hpt' : φ 1 (faceCoord a.1.1) = faceCoord a'.1.1 :=
    injective_spherePoint ((onSphere_spherePoint (φ 1) _).symm.trans hpt)
  refine ⟨hpt', ?_, Prod.ext (congrArg MarkedPoint.colour h).symm
    (congrArg MarkedPoint.positive h).symm⟩
  have hvec : (mfderiv (𝓡 2) (𝓡 2) d (facePoint a.1.1)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) facePoint a.1.1 a.1.2.1) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) facePoint a'.1.1 a'.1.2.1 := by
    have key : ∀ {p q : MarkedPoint C (ClosedOrientedManifold.sphere 2)}, p = q →
        (p.vec : EuclideanSpace ℝ (Fin 2)) = q.vec := by
      rintro p q rfl
      rfl
    exact key h
  exact ((isLocalDiffeomorph_spherePoint (φ 1 (faceCoord a.1.1))).mfderivToContinuousLinearEquiv
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)).injective (mfderiv_spherePoint_eq_of_comp_eq (hev a)
      (hasFDerivAt_faceCoord _) (hev a') (hasFDerivAt_faceCoord _)
      (funext fun w => (hd _).trans (onSphere_spherePoint (φ 1) w)) (d.mdifferentiable (by simp) _)
      (((φ.contDiff_apply 1).differentiable (by simp)) _) hpt' hvec)

/-- **The ribbons follow.** -/
theorem cylinder_eq_map_of_surfaceIso {B B' : Boundary C} (φ : PlaneMotion)
    (g : SurfaceIso (faceSphere B) (faceSphere B'))
    (hg : ∀ x, g.toDiffeomorph x = φ.sphereDiffeo 1 x) :
    B'.cylinder = B.cylinder.map (motionMap fun _ => φ 1) := by
  have hcd : ContDiff ℝ ∞ fun p : ℝ × ℂ => φ 1 p.2 := (φ.contDiff_apply 1).comp contDiff_snd
  have hup : ∀ q : ℝ × ℝ × ℝ, fderiv ℝ (motionMap fun _ => φ 1) q (0, 0, 1) = (0, 0, 1) :=
    fun q => fderiv_apply_of_hasDerivAt ((contDiff_motionMap hcd).differentiable (by simp) q) (by
      have : (fun s : ℝ => motionMap (fun _ => φ 1) (q + s • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) =
          fun s => ((motionMap (fun _ => φ 1) q).1, (motionMap (fun _ => φ 1) q).2.1,
            q.2.2 + s) := by
        funext s
        simp [motionMap]
      rw [this]
      exact (hasDerivAt_const (0 : ℝ) _).prodMk ((hasDerivAt_const (0 : ℝ) _).prodMk
        ((hasDerivAt_id (0 : ℝ)).const_add q.2.2)))
  have key : ∀ (a : B.pts) (a' : B'.pts),
      MarkedPoint.map g.toDiffeomorph (faceMark B a) = faceMark B' a' →
      a'.1.2.2 = a.1.2.2 ∧ ∀ t x y w : ℝ,
        motionMap (fun _ => φ 1) (a.1.1.1, a.1.1.2, t) = (a'.1.1.1, a'.1.1.2, t) ∧
        fderiv ℝ (motionMap fun _ => φ 1) (a.1.1.1, a.1.1.2, t) (0, 0, x) = (0, 0, x) ∧
        fderiv ℝ (motionMap fun _ => φ 1) (a.1.1.1, a.1.1.2, t)
            (y * a.1.2.1.1, y * a.1.2.1.2, w) = (y * a'.1.2.1.1, y * a'.1.2.1.2, w) := by
    intro a a' h
    obtain ⟨h1, h2, h3⟩ := apply_faceCoord_of_map_faceMark φ hg a a' h
    refine ⟨h3, fun t x y w => ⟨?_, ?_, ?_⟩⟩
    · show ((facePlane (φ 1 (faceCoord a.1.1))).1, (facePlane (φ 1 (faceCoord a.1.1))).2, t) = _
      rw [h1, facePlane_faceCoord]
    · rw [show ((0, 0, x) : ℝ × ℝ × ℝ) = x • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
        map_smul, hup]
    · rw [show ((y * a.1.2.1.1, y * a.1.2.1.2, w) : ℝ × ℝ × ℝ) =
          y • (a.1.2.1.1, a.1.2.1.2, (0 : ℝ)) + w • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
        map_add, map_smul, map_smul, hup, fderiv_motionMap_horizontal hcd, h2, faceLin_apply]
      simp
  refine Prod.ext (Subset.antisymm ?_ ?_) ?_
  · rintro _ ⟨a', ha', t, ht, x, hx, y, hy, w, rfl⟩
    obtain ⟨-, ⟨a, rfl⟩, ha⟩ : faceMark B' ⟨a', ha'⟩ ∈
        MarkedPoint.map g.toDiffeomorph '' (faceSphere B).marks :=
      g.image_marks.symm ▸ mem_range_self _
    obtain ⟨hc, hk⟩ := key a ⟨a', ha'⟩ ha
    refine ⟨_, ⟨a.1, a.2, t, ht, x, hx, y, hy, w, rfl⟩, ?_⟩
    obtain ⟨k1, k2, k3⟩ := hk t (x * outward a.1.2.2.2) y w
    replace hc : a'.2.2 = a.1.2.2 := hc
    refine Prod.ext k1 (Prod.ext ?_ (Prod.ext k3 (congrArg Prod.fst hc).symm))
    exact k2.trans (by rw [hc])
  · rintro _ ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    obtain ⟨a', ha'⟩ : MarkedPoint.map g.toDiffeomorph (faceMark B ⟨a, ha⟩) ∈
        (faceSphere B').marks :=
      g.image_marks.subset ⟨_, mem_range_self _, rfl⟩
    obtain ⟨hc, hk⟩ := key ⟨a, ha⟩ a' ha'.symm
    obtain ⟨k1, k2, k3⟩ := hk t (x * outward a.2.2.2) y w
    refine ⟨a'.1, a'.2, t, ht, x, hx, y, hy, w, ?_⟩
    simp only [k1, k2, k3, hc]
  · simp [Figure.map, Boundary.cylinder]

variable [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [Linear ℂ C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}
  {S T : ParametrizedSurface} {n : ℕ}

/-- **Moves of the vectors of rows.** A morphism represented by the end of a motion with the trace
`k` follows morphisms into the row by the evaluation of `k`. -/
theorem map_cylinderMor_rowVec (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) (π π' : Placement n) (P : StandardSphere S n)
    (Q : StandardSphere T n) (f : Morphism S T) {h : S.surface.carrier ≃ₜ T.surface.carrier}
    (hf : f.IsRepresentedBy h) (hw : f.weight = 0) (φ : PlaneMotion)
    (hφ : (π.model P).Represents (π'.model Q) ⟨h, hf.fst⟩ (φ.sphereDiffeo 1))
    {Y Y' : FreeMonoidalCategory (C × Bool)} (hY : RibbonDiagramB.ends Y ≠ [])
    (hY' : RibbonDiagramB.ends Y' ≠ []) (l : T.index → C)
    (hB : (RibbonDiagramB.boundary Y).pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (f.perm (P.order k)), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hB' : (RibbonDiagramB.boundary Y').pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), π'.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (Q.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (k : RibbonDiagramB C Y Y')
    (hk : k.figure = (RibbonDiagramB.boundary Y).cylinder.map (motionMap φ))
    (u : 𝟙_ C ⟶ RibbonDiagramB.obj Y) :
    Th.functor.map (cylinderMor (π.model P) (π'.model Q) f l)
        (rowVec M hθ hproj π P (fun i => l (f.perm i)) hY hB u) =
      rowVec M hθ hproj π' Q l hY' hB' (u ≫ RibbonDiagramB.eval θ k) := by
  obtain ⟨g, hg', hcyl⟩ := exists_cylinderMor_eq_of_represents π π' P Q _ _ l f hf hw hφ hB hB'
  have hg (x) : g.toDiffeomorph x = φ.sphereDiffeo 1 x := congrArg (· x) hg'
  have key := map_ofIso_ballMap M hθ hproj hY hY' φ k hk
    (cylinder_eq_map_of_surfaceIso φ g hg) g hg u
  rw [hcyl]
  show Th.functor.map _ (Th.functor.map _ _) = Th.functor.map _ _
  rw [← key]
  simp only [Functor.map_comp]
  have hinv : Cob.ofIso (L := cobordismLaws C) (S := ⟨faceSphere (RibbonDiagramB.boundary Y)⟩)
        (T := ⟨(π.model P).decorate fun i => l (f.perm i)⟩)
        (π.placeIso P _ (fun i => l (f.perm i)) hB) ≫
      Cob.ofIso (L := cobordismLaws C) (S := ⟨(π.model P).decorate fun i => l (f.perm i)⟩)
        (T := ⟨faceSphere (RibbonDiagramB.boundary Y)⟩)
        (π.placeIso P _ (fun i => l (f.perm i)) hB).symm =
      𝟙 (⟨faceSphere (RibbonDiagramB.boundary Y)⟩ : Cob (cobordismLaws C)) := by
    rw [Cob.ofIso_comp_ofIso, SurfaceIso.trans_symm]
    exact Cob.ofIso_refl _
  have := congrArg (fun m => Th.functor.map m (ballMap hproj hY M (RibbonDiagramB.id Y) hθ u)) hinv
  simp only [Functor.map_comp] at this
  refine congrArg (fun x => Th.functor.map _ (Th.functor.map _ x))
    (Eq.trans ?_ (this.trans ?_))
  · rfl
  · rw [CategoryTheory.Functor.map_id]
    rfl

end BordismPresentation.ModularFunctor

end
