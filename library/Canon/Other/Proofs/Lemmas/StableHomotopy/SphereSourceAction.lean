import Canon.Other.Proofs.Lemmas.StableHomotopy.BaseCutSection
import Canon.Other.Proofs.Lemmas.StableHomotopy.LineBase
import Canon.Other.Proofs.Lemmas.StableHomotopy.PlainExtended
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereSourceGroups
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableSpanColimit
import Canon.Other.Proofs.StableHomotopy.SphereClass

/-!
# The action of a reflection on the source of a family of spheres, one degree above the bottom

For at least two coordinates a class one degree above the bottom lies over points of the base with
a vector not orthogonal to the frame, so over the orbits of the elements that fix a coordinate `a`.
So a symmetry that commutes with these elements and reverses the coordinate `a` alone fixes it;
the reflection of the universal family of `n`-spheres is one.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open Topology.Homotopy OnePoint CategoryTheory Spectrum LinkHomology CubeLoop

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

namespace ThomDatum.SphereFibration

variable {D : ThomDatum ι} (S : D.SphereFibration)

theorem structureMap_levelCollapse (t : I) (b : Quotient (S.orbitSetoid q))
    (w : SphereWedge (Fintype.card (ι ⊕ Fin q)) Unit) :
    S.sphereSource.structureMap (q + 1) (t, S.levelCollapse q (b, w)) =
      S.levelCollapse (q + 1) (S.raiseOrbit b,
        (coordinateSphere ι (q + 1)).symm (suspendVector q (t, coordinateSphere ι q w))) := by
  induction b using Quotient.inductionOn with
  | _ p =>
    refine congrArg (Quotient.mk (S.sphereSetoid (q + 1))) (Prod.ext rfl (Prod.ext rfl ?_))
    exact ((coordinateSphere ι (q + 1)).apply_symm_apply _).symm

theorem levelCollapse_suspend_base (t : I) (b : Quotient (S.orbitSetoid (q + 1))) :
    S.levelCollapse (q + 1) (b, (coordinateSphere ι (q + 1)).symm
      (suspendVector q (t, coordinateSphere ι q SphereWedge.base))) =
      S.sphereSource.base (q + 2) := by
  rw [coordinateSphere_base, suspendVector_collapse q t ∞ (.inr (.inr rfl)),
    show (coordinateSphere ι (q + 1)).symm ∞ = SphereWedge.base from
      (coordinateSphere ι (q + 1)).injective
        (((coordinateSphere ι (q + 1)).apply_symm_apply _).trans
          (coordinateSphere_base ι (q + 1)).symm)]
  exact (S.isBaseCollapse_levelCollapse (q + 1)).apply_base b

open scoped Classical in
/-- If the base of a loop lifts to the orbits of the elements fixing a coordinate, whose
translation moves homotopically to the suspension, then the suspensions of the loop and of its
translate are homotopic. -/
theorem homotopic_suspendLoop_translate {m : ℕ} {C : Type} [TopologicalSpace C] (g : S.symmetries)
    (d : BaseCut (Quotient (S.orbitSetoid q)) m (Fintype.card (ι ⊕ Fin q)))
    (β : (Fin m → ℝ) → C) (hβ : ContinuousOn β d.support) (p : C → Quotient (S.orbitSetoid q))
    (hp : ∀ y ∈ d.support, p (β y) = d.base y)
    (J : C(I × C, Quotient (S.orbitSetoid (q + 1))))
    (h0 : ∀ c, J (0, c) = S.raiseOrbit (p c))
    (h1 : ∀ c, J (1, c) = S.raiseOrbit (S.smulOrbit g (p c))) :
    GenLoop.Homotopic (suspendLoop _ (d.loop (S.isBaseCollapse_levelCollapse q)))
      (suspendLoop _ (mapLoop (S.sphereSmulHom g) (d.loop (S.isBaseCollapse_levelCollapse q)))) := by
  let hπ := S.isBaseCollapse_levelCollapse q
  let c : I × (Fin (m + 1) → I) → Fin m → ℝ := fun z => cubeCoe m (Fin.tail z.2)
  have hc : Continuous c := (cubeCoe m).continuous.comp
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd)
  let w : I × (Fin (m + 1) → I) → SphereWedge (Fintype.card (ι ⊕ Fin (q + 1))) Unit := fun z =>
    (coordinateSphere ι (q + 1)).symm
      (suspendVector q (z.2 0, coordinateSphere ι q (collapseOutside _ (d.map (c z)))))
  have hw : Continuous w := (coordinateSphere ι (q + 1)).symm.continuous.comp
    ((continuous_collapseMap (isOpenEmbedding_suspensionChart q)).comp
      (((continuous_apply 0).comp continuous_snd).prodMk
        ((coordinateSphere ι q).continuous.comp
          ((collapseOutside _).continuous.comp (d.map.continuous.comp hc)))))
  have hbase : ∀ z : I × (Fin (m + 1) → I), ∀ b, c z ∈ frontier d.support →
      S.levelCollapse (q + 1) (b, w z) = S.sphereSource.base (q + 2) := fun z b hz => by
    show S.levelCollapse (q + 1) (b, (coordinateSphere ι (q + 1)).symm _) = _
    rw [collapseOutside_eq_base (d.le_norm _ hz)]
    exact S.levelCollapse_suspend_base _ b
  let H : I × (Fin (m + 1) → I) → S.sphereSource.space (q + 2) := fun z =>
    if c z ∈ d.support then S.levelCollapse (q + 1) (J (z.1, β (c z)), w z)
    else S.sphereSource.base (q + 2)
  have hH : Continuous H := by
    refine continuous_if (fun z hz => hbase z _ (hc.frontier_preimage_subset d.support hz))
      ((S.levelCollapse (q + 1)).continuous.comp_continuousOn ?_) continuousOn_const
    have hs : closure {z | c z ∈ d.support} ⊆ {z | c z ∈ d.support} :=
      (d.isClosed_support.preimage hc).closure_eq.subset
    exact (J.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk
      (hβ.comp hc.continuousOn hs))).prodMk hw.continuousOn
  have hmap : ∀ (y : Fin (m + 1) → I) (u : S.sphereSource.space (q + 1)),
      u = S.sphereSource.base (q + 1) →
        S.sphereSource.structureMap (q + 1) (y 0, u) = S.sphereSource.base (q + 2) :=
    fun y u hu => S.sphereSource.structureMap_collapse _ _ _ (Or.inr (Or.inr hu))
  refine ⟨⟨⟨⟨H, hH⟩, fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · show H (0, y) = S.sphereSource.structureMap (q + 1) (y 0, d.loop hπ (Fin.tail y))
    simp only [H, BaseCut.loop_apply]
    split_ifs with h
    · rw [structureMap_levelCollapse, h0, hp _ h]
    · exact (hmap y _ rfl).symm
  · show H (1, y) = S.sphereSource.structureMap (q + 1)
      (y 0, (S.sphereSmulHom g).app (q + 1) (d.loop hπ (Fin.tail y)))
    simp only [H, BaseCut.loop_apply]
    split_ifs with h
    · have e : (S.sphereSmulHom g).app (q + 1)
          (S.levelCollapse q (d.base (c (1, y)), collapseOutside _ (d.map (c (1, y))))) =
          S.levelCollapse q (S.smulOrbit g (d.base (c (1, y))),
            collapseOutside _ (d.map (c (1, y)))) := by
        induction d.base (c (1, y)) using Quotient.inductionOn with
        | _ b => exact S.smulSphereClass_levelCollapse g b _
      rw [e, structureMap_levelCollapse, h1, hp _ h]
    · exact (hmap y _ ((S.sphereSmulHom g).map_base _)).symm
  · show H (t, y) = suspendLoop _ (d.loop hπ) y
    rw [show suspendLoop _ (d.loop hπ) y = S.sphereSource.base (q + 2) from
      (suspendLoop _ (d.loop hπ)).2 y hy]
    simp only [H]
    split_ifs with h
    · obtain ⟨i, hi⟩ := hy
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · show S.levelCollapse (q + 1) (_, (coordinateSphere ι (q + 1)).symm _) = _
        rw [show suspendVector q (y 0, _) = ∞ from suspendVector_collapse q _ _ (hi.imp id Or.inl),
          ← suspendVector_collapse q (y 0) ∞ (.inr (.inr rfl)), ← coordinateSphere_base ι q]
        exact S.levelCollapse_suspend_base _ _
      · exact hbase _ _ (mem_frontier_of_boundary d.subset_cube ⟨j, hi⟩ h)
    · rfl

/-- One degree above the bottom, a symmetry that commutes with the elements of the group fixing a
coordinate and reverses that coordinate alone fixes every class. -/
theorem stableHomotopyMap_sphereSmulHom_succ (hι : 2 ≤ Fintype.card ι) (a : ι) (g : S.symmetries)
    (hg : ∀ h, S.FixesCoord a h → Commute (g : D.K) h)
    (hρ : ∀ i j, (D.ρ (g : D.K)).1 i j = if i = j then (if i = a then -1 else 1) else 0)
    {k : ℤ} (hk : k = Fintype.card ι) (c : S.sphereSource.StableHomotopyGroup k) :
    stableHomotopyMap (S.sphereSmulHom g) k c = c := by
  obtain ⟨q, hN⟩ := exists_rep_at c
  have h : ((Fintype.card (ι ⊕ Fin q) + 1 : ℕ) : ℤ) = (q + 1 : ℕ) + k := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨f, rfl⟩ := hN _ _ h (by omega)
  obtain ⟨d, v, hf, hv⟩ := (S.isBaseCollapse_levelCollapse q).exists_homotopic_cut_section
    (r := Fintype.card ι) (by omega) f S.spanMap S.continuous_spanMap S.exists_isUnit_spanMap
  obtain ⟨l, hl⟩ := S.exists_lineLift a (q := q)
  obtain ⟨J, h0, h1⟩ := S.exists_lineHomotopy a (q := q) g hg hρ
  obtain ⟨β, hβ, hpβ⟩ : ∃ β : (Fin (Fintype.card (ι ⊕ Fin q) + 1) → ℝ) →
      Quotient (S.lineSetoid a q), ContinuousOn β d.support ∧
        ∀ y ∈ d.support, S.forgetLine a (β y) = d.base y := by
    classical
    let b : (Fin (Fintype.card (ι ⊕ Fin q) + 1) → ℝ) → Quotient (S.lineSetoid a q) := fun y =>
      if hy : y ∈ d.support then l ⟨(d.base y, v y), hv y hy⟩
      else Quotient.mk _ (UniversalSpace.point, Frame.standard ι q)
    refine ⟨b, ?_, fun y hy => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (l.continuous.comp (Continuous.subtype_mk
        (d.continuousOn_base.domRestrict.prodMk (v.continuous.comp continuous_subtype_val))
        fun y : d.support => hv y.1 y.2)).congr fun y => ?_
      simp only [Function.comp_apply, Set.domRestrict_apply, b, dif_pos y.2]
    · simp only [b, dif_pos hy]
      exact hl _
  obtain ⟨H⟩ := hf
  let gd := mapLoop (S.sphereSmulHom g) (d.loop (S.isBaseCollapse_levelCollapse q))
  calc stableHomotopyMap (S.sphereSmulHom g) k (.mk ⟨q + 1, _, h, f⟩)
      = stableHomotopyMap (S.sphereSmulHom g) k
          (.mk ⟨q + 1, _, h, d.loop (S.isBaseCollapse_levelCollapse q)⟩) :=
        congrArg _ (Quot.sound (Step.homotopic h ⟨H⟩))
    _ = .mk ⟨q + 1, _, h, gd⟩ := rfl
    _ = .mk (Representative.suspend (E := S.sphereSource) (k := k) ⟨q + 1, _, h, gd⟩) :=
        Quot.sound (Step.suspend _)
    _ = .mk (Representative.suspend (E := S.sphereSource) (k := k)
          ⟨q + 1, _, h, d.loop (S.isBaseCollapse_levelCollapse q)⟩) :=
        (Quot.sound (Step.homotopic _ (S.homotopic_suspendLoop_translate g d β hβ
          (S.forgetLine a) hpβ J h0 h1))).symm
    _ = .mk ⟨q + 1, _, h, d.loop (S.isBaseCollapse_levelCollapse q)⟩ :=
        (Quot.sound (Step.suspend _)).symm
    _ = .mk ⟨q + 1, _, h, f⟩ := (Quot.sound (Step.homotopic h ⟨H⟩)).symm

end ThomDatum.SphereFibration

namespace StableSymmetryType.Splitting

variable {P : StableSymmetryType} {n : ℕ} (hn : 0 < n)
  (τ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- The reflection commutes with the elements of sign one that fix the reflected coordinate. -/
theorem commute_sphereSymmetry (x : TwoGroup) (h : P.extended (sphereCoords n) n)
    (hh : (P.sphereFibration n hn).FixesCoord ⟨n - 1, last_mem_stageCoords hn 1⟩ h) :
    Commute (τ.sphereSymmetry hn x : P.extended (sphereCoords n) n) h := by
  obtain ⟨g, rfl⟩ := P.exists_toExtended_eq (disjoint_stageCoords n 1) h hh.1
  obtain ⟨m, rfl⟩ := P.exists_pullbackMap_eq_of_rows
    ((sphereCoords n).erase_subset (n - 1)) g fun i j hi => by
      obtain rfl : i = ⟨n - 1, last_mem_stageCoords hn 1⟩ := Subtype.ext (by simpa [i.2] using hi)
      have e : (P.extendedRho (sphereCoords n) n (disjoint_stageCoords n 1)
          (P.toExtended _ n (disjoint_stageCoords n 1) g)).1 _ j = _ := hh.2 j
      rwa [coe_extendedRho_toExtended] at e
  exact (τ.commute_signHom (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1) m _).symm

/-- The reflection fixes every class one degree above the bottom of the source of the family of
`n`-spheres. -/
theorem stableHomotopyMap_borelSource_succ (x : TwoGroup) {k : ℤ} (hk : k = (n : ℤ) + 1)
    (c : ((P.sphereFibration n hn).borelSource (τ.sphereSymmetry hn)).V.StableHomotopyGroup k) :
    stableHomotopyMap (((P.sphereFibration n hn).borelSource (τ.sphereSymmetry hn)).ρ x) k c = c := by
  rcases (show ∀ z : TwoGroup, z = 1 ∨ z = Multiplicative.ofAdd 1 by decide) x with rfl | rfl
  · rw [map_one]
    exact congrFun (Spectrum.stableHomotopyMap_id _ k) c
  have hc : Fintype.card (sphereCoords n) = n + 1 := by
    rw [Fintype.card_coe]
    simp [stageCoords]
  refine (P.sphereFibration n hn).stableHomotopyMap_sphereSmulHom_succ (by omega)
    ⟨n - 1, last_mem_stageCoords hn 1⟩ (τ.sphereSymmetry hn _)
    (fun h hh => τ.commute_sphereSymmetry hn _ h hh) (fun i j => ?_) (by omega) c
  change (P.extendedRho _ n (disjoint_stageCoords n 1) (τ.signHom (last_mem_stageCoords hn 1)
    ((MulEquiv.ofBijective signToTwo ⟨signToTwo_injective, signToTwo_surjective⟩).symm
      (Multiplicative.ofAdd 1)))).1 i j = _
  rw [show (MulEquiv.ofBijective signToTwo ⟨signToTwo_injective, signToTwo_surjective⟩).symm
      (Multiplicative.ofAdd (1 : ZMod 2)) = -1 from
    (MulEquiv.symm_apply_eq _).2 (by decide), τ.coe_extendedRho_signHom, Matrix.diagonal_apply]
  refine if_congr Iff.rfl ?_ rfl
  by_cases hi : (i : ℕ) = n - 1
  · rw [if_pos hi, if_pos (Subtype.ext hi)]
    norm_num
  · rw [if_neg hi, if_neg fun e => hi (congrArg Subtype.val e)]

end StableSymmetryType.Splitting

end StableHomotopy

end Canon

end
