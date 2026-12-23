/-
Open subsets of a closed surface with finite complement.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.Lemmas.Knot.FibreGroup
import Canon.Lemmas.Surface.BandModel
import Canon.Lemmas.Surface.ComplFinset
import Canon.Lemmas.Surface.DiscFillingSurjective
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Lemmas.Surface.StandardCut
import Canon.Lemmas.Surface.SurfaceGroupCentre
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Topology.PuncturedDiscRetraction
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.Peripheral

/-!
# Open subsets of a closed surface with finite complement

Let `U` be a closed oriented surface of genus `g` without `k` points.  Its fundamental group is
torsion-free, free for `k ≥ 1`, and unless `U` is the sphere a small circle about a point of `U`
is not trivial off the point: otherwise filling the point would be bijective on fundamental
groups, but the two groups are free of different ranks, or one is free and the other its quotient
by a relator, free groups being Hopfian.

## Main results

* `Surface.IsOfType.of_finite_compl`, `Surface.IsOfType.compl_singleton_of_finite_compl`
* `Surface.IsOfType.isFreeGroup_of_puncture`, `Surface.isMulTorsionFree_fundamentalGroup_opens`
* `Surface.IsOfType.subsingleton_fundamentalGroup`, `Surface.IsOfType.map_circle_ne_one`
-/

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open FundamentalGroup (map fromPath)

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S] {g k : ℕ}

/-- A closed surface less finitely many points has the type of their number. -/
theorem IsOfType.of_finite_compl {M : Type} [TopologicalSpace M] [T1Space M]
    (hM : IsOfType M g 0 0) (U : Opens M) (hU : ((U : Set M)ᶜ).Finite) :
    IsOfType U g 0 ((U : Set M)ᶜ).ncard := by
  have h := hM.compl_finset_opens hU.toFinset
  have hUeq : (⟨(hU.toFinset : Set M)ᶜ, hU.toFinset.finite_toSet.isClosed.isOpen_compl⟩ :
      Opens M) = U := Opens.ext (by simp)
  rw [hUeq] at h
  rwa [ncard_eq_toFinset_card _ hU, ← zero_add hU.toFinset.card]

/-- Leaving out a point adds a puncture. -/
theorem IsOfType.compl_singleton_of_finite_compl [T1Space S] (hS : IsOfType S g 0 k) (y : S) :
    IsOfType ({y}ᶜ : Set S) g 0 (k + 1) := by
  refine (hS.compl_finset {y}).of_homeomorph ?_
  exact Homeomorph.setCongr (by ext z; simp; rfl)

/-- The group of a surface of type `(g, 0, k + 1)` is free on `2 g + k` generators. -/
theorem IsOfType.nonempty_mulEquiv_freeGroup_of_puncture (hS : IsOfType S g 0 (k + 1))
    (hgk : 0 < g + k) (x : S) :
    Nonempty (FundamentalGroup S x ≃* FreeGroup (Fin (2 * g + k))) := by
  have hT : IsOfType ↥(BandModel.loneCarrier g k) g (k + 1) 0 :=
    (BandModel.isMarked_loneCarrier_outerChain hgk).isOfType
  obtain ⟨h⟩ := hS.nonempty_homotopyEquiv hT (by omega)
  obtain ⟨F⟩ := hT.nonempty_mulEquiv_freeGroup k.succ_pos (h x)
  exact ⟨((FundamentalGroup.mulEquivOfHomotopyEquiv h x).trans F).trans
    (FreeGroup.freeGroupCongr (finCongr (by omega)))⟩

/-- The group of a punctured surface is free. -/
theorem IsOfType.isFreeGroup_of_puncture (hS : IsOfType S g 0 (k + 1)) (hgk : 0 < g + k)
    (x : S) :
    IsFreeGroup (FundamentalGroup S x) :=
  let ⟨F⟩ := hS.nonempty_mulEquiv_freeGroup_of_puncture hgk x
  IsFreeGroup.ofMulEquiv F.symm

/-- The groups of open connected pieces of an oriented surface are torsion-free. -/
theorem isMulTorsionFree_fundamentalGroup_opens {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] (o : Manifold.Orientation (𝓡 2) M) (U : Opens M) [ConnectedSpace U]
    (x : U) : IsMulTorsionFree (FundamentalGroup U x) :=
  (Canon.isMulTorsionFree_and_noncommutingPairsFree_of_surface (I := 𝓡 2) (by simp)
    (fun _ => BoundarylessManifold.isInteriorPoint) (o.restrictOpens U).toOther x).1

/-- The sphere and the plane are simply connected. -/
theorem IsOfType.subsingleton_fundamentalGroup (hS : IsOfType S 0 0 k) (hk : k ≤ 1) (x : S) :
    Subsingleton (FundamentalGroup S x) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · obtain ⟨d⟩ := hS.nonempty_homeomorph_standard
    obtain ⟨G⟩ := nonempty_fundamentalGroup_standard_mulEquiv 0 (d x)
    have : Subsingleton (PresentedGroup {surfaceRelator 0}) :=
      (PresentedGroup.mk_surjective _).subsingleton
    have : Subsingleton (FundamentalGroup (standard 0) (d x)) := G.injective.subsingleton
    exact (FundamentalGroup.map_homeomorph_bijective d x).1.subsingleton
  · obtain ⟨y⟩ : Nonempty (standard 0) :=
      (isOfType_of_homeomorph_standard (Homeomorph.refl (standard 0))).connectedSpace.toNonempty
    obtain ⟨T, _, hT⟩ : ∃ (T : Type) (_ : TopologicalSpace T), IsOfType T 0 1 0 := by
      obtain ⟨D, hD, -⟩ := StandardCut.exists_isOpenEmbedding_cap 0
      exact ⟨_, _, fun _ => D, ∅, fun _ => hD, Subsingleton.pairwise, by simp, rfl,
        ⟨Homeomorph.refl _⟩⟩
    obtain ⟨e⟩ := hS.nonempty_homotopyEquiv hT rfl
    have := hT.simplyConnectedSpace
    have := e.simplyConnectedSpace
    infer_instance

/-- Filling a point of a surface other than the sphere is not injective on the fundamental
group. -/
theorem IsOfType.not_injective_of_surjective {W : Type} [TopologicalSpace W]
    (hS : IsOfType S g 0 k) (hW : IsOfType W g 0 (k + 1)) (hgk : 0 < g + k) {w : W} {x : S}
    {φ : FundamentalGroup W w →* FundamentalGroup S x} (hφ : Surjective φ) : ¬ Injective φ := by
  intro hinj
  obtain ⟨FW⟩ := hW.nonempty_mulEquiv_freeGroup_of_puncture (by omega) w
  let Φ := MulEquiv.ofBijective φ ⟨hinj, hφ⟩
  rcases k with _ | m
  · obtain ⟨d⟩ := hS.nonempty_homeomorph_standard
    obtain ⟨G⟩ := nonempty_fundamentalGroup_standard_mulEquiv g (d x)
    let D := MulEquiv.ofBijective (map (d : C(S, standard g)) x)
      (FundamentalGroup.map_homeomorph_bijective d x)
    let rel : FreeGroup (Fin (2 * g)) ≃* FreeGroup (Fin g ⊕ Fin g) :=
      FreeGroup.freeGroupCongr ((finCongr (by omega)).trans finSumFinEquiv.symm)
    let T : PresentedGroup {surfaceRelator g} ≃* FreeGroup (Fin g ⊕ Fin g) :=
      (((D.trans G).symm.trans Φ.symm).trans FW).trans rel
    have hend : Injective (T.toMonoidHom.comp (PresentedGroup.mk {surfaceRelator g})) :=
      Canon.injective_of_surjective_freeGroup (T.surjective.comp (PresentedGroup.mk_surjective _))
    refine surfaceRelator_ne_one (m := g) (by omega) (hend ?_)
    rw [map_one]
    exact (congrArg T (PresentedGroup.one_of_mem rfl)).trans (map_one T)
  · by_cases hgm : 0 < g + m
    swap
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ m = 0 := by omega
      have := hS.subsingleton_fundamentalGroup le_rfl x
      have : Subsingleton (FreeGroup (Fin (2 * 0 + (0 + 1)))) :=
        ((FW.symm.trans Φ).injective).subsingleton
      exact FreeGroup.of_ne_one 0 (Subsingleton.elim (FreeGroup.of (0 : Fin (2 * 0 + (0 + 1)))) 1)
    obtain ⟨FS⟩ := hS.nonempty_mulEquiv_freeGroup_of_puncture hgm x
    let T : FreeGroup (Fin (2 * g + (m + 1))) ≃* FreeGroup (Fin (2 * g + m)) :=
      (FW.symm.trans Φ).trans FS
    have h := ((Canon.abelianizedEquivOfFreeGroup (MulEquiv.refl _)).symm.trans
      (Canon.abelianizedEquivOfFreeGroup T)).toIntLinearEquiv.finrank_eq
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    omega

/-- On a surface other than the sphere a circle round a point is not trivial off the point. -/
theorem IsOfType.map_circle_ne_one [T2Space S] (hS : IsOfType S g 0 k) (hgk : 0 < g + k)
    {D : EuclideanSpace ℝ (Fin 2) → S} (hD : IsOpenEmbedding D) {y : S} (h0 : D 0 = y)
    (c : C(Circle, ↥({y}ᶜ : Set S))) (hc : ∀ z, (c z : S) = D (circlePlane z)) :
    map c 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1)) ≠ 1 := by
  subst h0
  intro h
  have hW := hS.compl_singleton_of_finite_compl (D 0)
  let Q : Set S := (D '' ball 0 1)ᶜ
  have hcQ : ∀ z, D (circlePlane z) ∈ Q := by
    rintro z ⟨v, hv, hvz⟩
    rw [hD.injective hvz, mem_ball_zero_iff, norm_circlePlane] at hv
    exact lt_irrefl _ hv
  let cQ : C(Circle, Q) := ⟨fun z => ⟨D (circlePlane z), hcQ z⟩,
    (hD.continuous.comp continuous_circlePlane).subtype_mk hcQ⟩
  have key : ∀ a b : C(Circle, ↥({D 0}ᶜ : Set S)), a = b →
      map a 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1)) = 1 →
      map b 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1)) = 1 := by
    rintro a _ rfl ha
    exact ha
  replace h := key c ((Canon.complBallToPunctured D).comp cQ)
    (ContinuousMap.ext fun z => Subtype.ext (hc z)) h
  have hbij := Canon.bijective_map_compl_image_ball hD (cQ 1)
  have hQ : map cQ 1 (Circle.powerLoopHom (Multiplicative.ofAdd 1)) = 1 :=
    hbij.1 (((FundamentalGroup.map_comp_apply _ cQ 1 _).symm.trans h).trans (map_one _).symm)
  have hι : IsEmbedding (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, S)) := IsEmbedding.subtypeVal
  have : PathConnectedSpace ({D 0}ᶜ : Set S) := hW.pathConnectedSpace
  have : PathConnectedSpace Q := by
    obtain ⟨H, -, h1, hfix⟩ := Canon.exists_puncturedDiscRetraction hD
    have hr : Surjective fun y : ({D 0}ᶜ : Set S) => (⟨(H (1, y) : S), h1 y⟩ : Q) := fun z =>
      ⟨Canon.complBallToPunctured D z,
        Subtype.ext (congrArg Subtype.val (hfix 1 (Canon.complBallToPunctured D z) z.2) :)⟩
    exact hr.pathConnectedSpace (by fun_prop)
  let ιQ : C(Q, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hl : ∀ t : unitInterval, ((Circle.powerLoop 1).map cQ.continuous) t =
      cQ (Circle.exp (2 * Real.pi * t)) := fun t => by
    show cQ (Circle.exp (2 * Real.pi * ((1 : ℤ) : ℝ) * t)) = _
    rw [Int.cast_one, mul_one]
  obtain ⟨-, huniv⟩ := existsUnique_monoidHom_of_compl_disc D hD ιQ hι
    Subtype.range_coe cQ (fun z => rfl) (((Circle.powerLoop 1).map cQ.continuous).cast
      (by simp) (by simp)) fun t => hl t
  obtain ⟨Ψ, hΨ, -⟩ := huniv (MonoidHom.id (FundamentalGroup Q (cQ 1))) hQ
  have hinjQ : Injective (map ιQ (cQ 1)) := fun a b hab =>
    ((DFunLike.congr_fun hΨ a).symm.trans (congrArg Ψ hab)).trans (DFunLike.congr_fun hΨ b)
  let J := MulEquiv.ofBijective _ hbij
  refine hS.not_injective_of_surjective hW hgk
    (φ := (map ιQ (cQ 1)).comp J.symm.toMonoidHom) ?_ (hinjQ.comp J.symm.injective)
  exact (map_surjective_of_compl_disc D hD ιQ hι Subtype.range_coe (cQ 1)).comp J.symm.surjective

end Surface
