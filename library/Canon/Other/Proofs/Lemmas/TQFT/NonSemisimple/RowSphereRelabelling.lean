import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.LineSphere
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MeridianGeneration
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PointMeridians
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSphere

/-!
# Simply connected decorated surfaces as spheres with a row of points

A simply connected decorated surface is relabelled to the sphere of a row, its points read at any
given places in any given order: a diffeomorphism to the round sphere puts them there, the ends of
the row are read off their colours and signs, and the signed degrees are the values of the class
on meridians, whose sum is zero. The class is then determined by its values on meridians.

## Main results

* `Canon.DecoratedSurface.exists_relabelling_rowSphere`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface

open SphereCurves (sphere₂ southPole)

variable {r : ℕ} [r.AtLeastTwo]

/-- The class has values of sum zero on suitable meridians of the points of a connected surface. -/
theorem exists_meridians_sum_eq_zero (T : DecoratedSurface r) [ConnectedSpace T.surface.carrier] :
    ∃ μ : Fin T.numPoints → C(Circle, T.Punctured),
      (∀ i, IsPointMeridian T.surface T.points (T.point i).proj (μ i)) ∧
        ∑ i, RelativeCohomologyOne.toHomologyHom T.omega (loopHomologyClass (μ i)) = 0 := by
  obtain ⟨μ, hμ, hsum, -⟩ := exists_pointMeridians (S := T.surface)
    (fun i ↦ (T.point i).proj) T.injective_point
  exact ⟨μ, hμ, (map_sum (RelativeCohomologyOne.toHomologyHom T.omega) _ _).symm.trans
    ((congrArg _ hsum).trans (map_zero _))⟩

/-- A simply connected decorated surface is relabelled to the sphere of a row whose places are the
given ones, its point `e j` becoming the end `j`. -/
theorem exists_relabelling_rowSphere (T : DecoratedSurface r)
    [SimplyConnectedSpace T.surface.carrier] (x : Fin T.numPoints → ℝ) (hx : StrictMono x)
    (e : Fin T.numPoints ≃ Fin T.numPoints) :
    ∃ (R : SphereRow r) (h : R.ends.length = T.numPoints) (L : Relabelling T R.sphere),
      (∀ j, R.place j = x (Fin.cast h j)) ∧ ∀ j, L.pointEquiv (e (Fin.cast h j)) = j := by
  have hinj : Injective fun p ↦ x (e.symm p) := hx.injective.comp e.symm.injective
  obtain ⟨D, hD, hbase, hpoint⟩ := T.exists_transport_sphere hinj
  obtain ⟨μ, hμ, hsum⟩ := T.exists_meridians_sum_eq_zero
  let v : Fin T.numPoints → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := fun p ↦
    RelativeCohomologyOne.toHomologyHom T.omega (loopHomologyClass (μ p))
  let ends : List (TangleEnd (UnrolledWeightModule r)) :=
    List.ofFn fun j ↦ (T.colour (e j), !T.sign (e j))
  have h : ends.length = T.numPoints := List.length_ofFn
  have hget : ∀ j, ends.get j = (T.colour (e (Fin.cast h j)), !T.sign (e (Fin.cast h j))) :=
    fun j ↦ List.get_ofFn _ j
  have hsigned : ∀ j, (if (ends.get j).2
      then (if T.sign (e (Fin.cast h j)) then (-1 : ℤ) else 1) • v (e (Fin.cast h j))
      else -((if T.sign (e (Fin.cast h j)) then (-1 : ℤ) else 1) • v (e (Fin.cast h j)))) =
      v (e (Fin.cast h j)) := fun j ↦ by
    rw [hget]
    cases T.sign (e (Fin.cast h j)) <;> simp
  let R : SphereRow r :=
    { ends := ends
      place := x ∘ Fin.cast h
      strictMono_place := hx.comp fun a b hab ↦ hab
      degree := fun j ↦ (if T.sign (e (Fin.cast h j)) then (-1 : ℤ) else 1) • v (e (Fin.cast h j))
      weightDegree_degree := fun j ↦ by
        rw [hget]
        exact T.omega_meridian _ _ (hμ _)
      sum_signedDegree := by
        rw [Finset.sum_congr rfl fun j _ ↦ hsigned j]
        exact (Equiv.sum_comp ((finCongr h).trans e) v).trans hsum }
  let q : Fin T.numPoints ≃ Fin ends.length := e.symm.trans (finCongr h.symm)
  have hq : ∀ p, R.point (q p) = ⟨D (T.point p).proj,
      differential (𝓡 2) (𝓡 2) D (T.point p).proj (T.point p).2⟩ := fun p ↦ by
    show linePoint (x (e.symm p)) = _
    exact (hpoint p).symm
  have hset : D '' T.points = R.sphere.points := by
    ext y
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨q p, congrArg Bundle.TotalSpace.proj (hq p)⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨p, rfl⟩ := q.surjective j
      exact ⟨_, ⟨p, rfl⟩, (congrArg Bundle.TotalSpace.proj (hq p)).symm⟩
  have hne : ∀ a, T.sign a = !(ends.get (q a)).2 := fun a ↦ by
    rw [hget]
    show T.sign a = !!T.sign (e (e.symm a))
    rw [Bool.not_not, e.apply_symm_apply]
  have : Subsingleton (singularHomology 1 R.sphere.surface.carrier) :=
    subsingleton_singularHomology_sphere₂
  have : Subsingleton (RealFirstCohomology R.sphere.surface.carrier) :=
    ⟨fun a b ↦ AddMonoidHom.ext fun z ↦ by rw [Subsingleton.elim z 0, map_zero, map_zero]⟩
  refine ⟨R, h,
    { toDiffeomorph := D
      preserves := hD
      pointEquiv := q
      range_basePoint := ?_
      point_eq := hq
      sign_eq := fun p ↦ (hne p).symm
      colour_eq := fun p ↦ by
        show (ends.get (q p)).1 = _
        rw [hget]
        exact congrArg T.colour (e.apply_symm_apply p)
      omega_eq := fun g hg hgD ↦ ?_
      lagrangian_eq := Submodule.ext fun a ↦ by simp [Subsingleton.elim a 0] },
    fun _ ↦ rfl, fun j ↦ ?_⟩
  · have hb : ∀ a, D (T.basePoint a) = southPole := hbase
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨(0 : Fin 1), (hb a).symm⟩
    · rintro _ ⟨_, rfl⟩
      obtain ⟨a, -⟩ := T.bijective_component.2
        (ConnectedComponents.mk (Classical.arbitrary T.surface.carrier))
      exact ⟨_, ⟨a, rfl⟩, hb a⟩
  · refine RelativeCohomologyOne.ext_pointMeridians (S := R.sphere.surface) (finite_range _)
      R.subsingleton_base ?_
    rintro _ ⟨j, rfl⟩ γ hγ
    obtain ⟨p, rfl⟩ : ∃ p, q p = j := q.surjective j
    have hmer : IsPointMeridian T.surface T.points (T.point p).proj (g.comp γ) := by
      have := hγ.map_diffeomorph (X := R.sphere.surface) (Y := T.surface) D.symm
        hD.symm_diffeomorph (Q := T.points) (fun y ↦ ?_) g hgD
      · exact ((congrArg (fun z : TangentBundle (𝓡 2) sphere₂.carrier ↦ D.symm z.proj) (hq p)).trans
          (D.symm_apply_apply _) : D.symm (R.point (q p)).proj = (T.point p).proj) ▸ this
      · constructor
        · exact fun hy ↦ hset.subset ⟨_, hy, D.apply_symm_apply y⟩
        · intro hy
          obtain ⟨z, hz, rfl⟩ := hset.superset hy
          exact (D.symm_apply_apply z).symm ▸ hz
    refine (RelativeCohomologyOne.toHomologyHom_map g hg T.omega _).trans ?_
    refine (congrArg (RelativeCohomologyOne.toHomologyHom T.omega)
      ((singularHomologyMap_loopHomologyClass g γ).trans
        (hmer.loopHomologyClass_eq (hμ p)))).trans ?_
    refine Eq.trans ?_ (R.omega_meridian_eq (q p) γ hγ).symm
    refine Eq.trans ?_ (hsigned (q p)).symm
    show v p = v (e (e.symm p))
    rw [e.apply_symm_apply]
  · show Fin.cast h.symm (e.symm (e (Fin.cast h j))) = j
    rw [e.symm_apply_apply]
    rfl

end Canon.DecoratedSurface

end
