import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreClasses
import Canon.Other.Proofs.Lemmas.StableHomotopy.ReverseLoop
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereSourceGroups

/-!
# Maps onto the bottom group of the loops of the source of a family of spheres

A map of a spectrum to the loops of the source of a family of spheres is onto in the bottom degree
as soon as, in every late level, a sphere of the spectrum and the loop coordinate together fill
one fibre of the family linearly: that fibre carries a generator of the bottom group.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open Topology.Homotopy OnePoint CategoryTheory Spectrum LinkHomology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace ThomDatum.SphereFibration

variable {D : ThomDatum ι} (S : D.SphereFibration)

/-- A level of the source stays a collapse after a change of the coordinates of the sphere. -/
theorem isBaseCollapse_comp {q N : ℕ}
    (Ψ : SphereWedge N Unit ≃ₜ SphereWedge (Fintype.card (ι ⊕ Fin q)) Unit)
    (hΨ : Ψ SphereWedge.base = SphereWedge.base) :
    CubeLoop.IsBaseCollapse
      ((S.levelCollapse q).comp
        ((ContinuousMap.id (Quotient (S.orbitSetoid q))).prodMap ⟨Ψ, Ψ.continuous⟩))
      (S.sphereSource.base (q + 1)) := by
  refine ⟨(S.isBaseCollapse_levelCollapse q).isQuotientMap.comp
    ((Homeomorph.refl _).prodCongr Ψ).isQuotientMap, fun b => ?_, fun a c h => ?_⟩
  · exact (congrArg (fun w => S.levelCollapse q (b, w)) hΨ).trans
      ((S.isBaseCollapse_levelCollapse q).apply_base b)
  · have e := (S.isBaseCollapse_levelCollapse q).eq_of_eq (a.1, Ψ a.2) (c.1, Ψ c.2) h
    exact ⟨Ψ.injective e.1, fun hne => e.2 fun h' => hne (Ψ.injective (h'.trans hΨ.symm))⟩

/-- A map to the loops of the source is onto in the bottom degree when, in every late level, it
sends a sphere and the loop coordinate linearly onto a fibre. -/
theorem surjective_of_fills_fibre {X : Spectrum} (η : X ⟶ S.sphereSource.loop) {k : ℤ}
    (hk : k + 2 = Fintype.card ι)
    (hη : ∀ q : ℕ, 2 * Fintype.card ι < q →
      ∃ (M : ℕ) (b₀ : UniversalSpace D.K × Frame ι q)
        (j : C(OnePoint (Fin M → ℝ), X.space (q + 1)))
        (L : (Fin M → ℝ) × ℝ ≃ₜ Ambient ι q), M + 1 = Fintype.card ι + q ∧
        j ∞ = X.base (q + 1) ∧
        ∀ (u : Fin M → ℝ) (a : ℝ),
          asPath (η.app (q + 1) (j (u : OnePoint (Fin M → ℝ)))) (intervalChart a) =
            Quotient.mk _ (b₀.1, b₀.2, (L (u, a) : OnePoint (Ambient ι q)))) :
    Function.Surjective (stableHomotopyMap η k) := by
  intro c
  let ev : S.sphereSource.loop.StableHomotopyGroup k →+ S.sphereSource.StableHomotopyGroup (k + 1) :=
    AddMonoidHom.mk' (S.sphereSource.loopHomotopyEquiv k) fun a b => loopHomotopyEquiv_add a b
  let H := (ev.comp (AddMonoidHom.mk' _ (stableHomotopyMap_add η (k := k)))).range
  suffices hH : ev c ∈ H by
    obtain ⟨x, hx⟩ := hH
    exact ⟨x, (S.sphereSource.loopHomotopyEquiv k).injective hx⟩
  obtain ⟨N₀, hN⟩ := exists_rep_at (ev c)
  let q := N₀ + 2 * Fintype.card ι + 1
  obtain ⟨M, b₀, j, L, hcard, hj, hjL⟩ := hη q (by omega)
  have h : ((M + 1 : ℕ) : ℤ) = (q + 1 : ℕ) + (k + 1) := by omega
  have := S.pathConnectedSpace_orbits (q := q) (by omega)
  -- the split of the last coordinate followed by the coordinates of the fibre
  let L' : (Fin (M + 1) → ℝ) ≃ₜ Ambient ι q :=
    Homeomorph.trans
      { toFun := fun v => (Fin.init v, v (Fin.last M))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun v => Fin.snoc_init_self v
        right_inv := fun p => Prod.ext (Fin.init_snoc (α := fun _ => ℝ) p.2 p.1)
          (Fin.snoc_last (α := fun _ => ℝ) p.2 p.1)
        continuous_toFun := (continuous_pi fun i : Fin M => continuous_apply i.castSucc).prodMk
          (continuous_apply (Fin.last M))
        continuous_invFun := Continuous.finSnoc continuous_fst continuous_snd } L
  let Ψ : SphereWedge (M + 1) Unit ≃ₜ SphereWedge (Fintype.card (ι ⊕ Fin q)) Unit :=
    ((sphereWedgeHomeomorphOnePoint (M + 1)).trans L'.onePointCongr).trans
      (coordinateSphere ι q).symm
  have hΨ : Ψ SphereWedge.base = SphereWedge.base := by
    show (coordinateSphere ι q).symm ∞ = SphereWedge.base
    rw [← coordinateSphere_base, Homeomorph.symm_apply_apply]
  obtain ⟨g, hg⟩ := hN (q + 1) (M + 1) h (by omega)
  rw [← hg]
  refine mem_of_isBaseCollapse (S.isBaseCollapse_comp Ψ hΨ) h (S.orbitClass b₀) H ?_ g
  have hm : ((M : ℕ) : ℤ) = (q + 1 : ℕ) + k := by push_cast at h ⊢; omega
  let f : Ω^ (Fin M) (X.space (q + 1)) (X.base (q + 1)) :=
    ⟨j.comp ⟨cubeToOnePoint, continuous_cubeToOnePoint⟩, fun y ⟨i, hi⟩ =>
      (congrArg j (dif_neg fun h => hi.elim (h i).1 (h i).2)).trans hj⟩
  refine ⟨.mk ⟨q + 1, M, hm, f⟩, congrArg (fun l => StableHomotopyGroup.mk
    (⟨q + 1, M + 1, h, l⟩ : S.sphereSource.Representative (k + 1))) (GenLoop.ext _ _ fun y => ?_)⟩
  show S.sphereSource.deloop (mapLoop η f) y =
    S.levelCollapse q (S.orbitClass b₀, Ψ (SphereWedge.mk () y))
  by_cases hy : y ∈ cubeInterior (M + 1)
  · have hinit : Fin.init y ∈ cubeInterior M := fun i => hy i.castSucc
    have hlast : y (Fin.last M) = intervalChart (ofCube ⟨y, hy⟩ (Fin.last M)) :=
      (congrFun (toCube_ofCube ⟨y, hy⟩) (Fin.last M)).symm
    show asPath (η.app (q + 1) (j (cubeToOnePoint (Fin.init y)))) (y (Fin.last M)) =
      S.collapseClass (S.orbitClass b₀,
        (coordinateSphere ι q).symm (L'.onePointCongr (cubeToOnePoint y)))
    rw [hlast, show cubeToOnePoint (Fin.init y) =
      ((ofCube ⟨Fin.init y, hinit⟩ : Fin M → ℝ) : OnePoint (Fin M → ℝ)) from dif_pos hinit, hjL,
      show cubeToOnePoint y = ((ofCube ⟨y, hy⟩ : Fin (M + 1) → ℝ) : OnePoint _) from dif_pos hy]
    exact (S.collapseClass_orbitPoint
      (b₀.1, b₀.2, (L' (ofCube ⟨y, hy⟩) : OnePoint (Ambient ι q)))).symm
  · obtain ⟨i, hi⟩ : ∃ i, y i = 0 ∨ y i = 1 := by
      simpa only [cubeInterior, Set.mem_ofPred_eq, not_forall, not_and_or, not_not] using hy
    refine ((S.sphereSource.deloop (mapLoop η f)).2 y ⟨i, hi⟩).trans (Eq.symm ?_)
    rw [SphereWedge.mk_eq_base ⟨i, hi⟩, hΨ]
    exact (S.isBaseCollapse_levelCollapse q).apply_base _

end ThomDatum.SphereFibration

end StableHomotopy

end Canon

end
