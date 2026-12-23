/-
The value of a node of a diagram read on the curves of the last colour.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.NodeValue
import Canon.Trisection.Proofs.Configuration
import Canon.Trisection.Proofs.Node.Bands
import Canon.Trisection.Proofs.Node.Circles

/-!
# The value of the node of a diagram

The cores of the tubes of a node of a diagram field are the curves of the last colour in the
surface, and the tubes are framed off the surface.  In coordinates about each curve the framed
circles of the tubes deform into the curves framed by the normal of the surface, possibly run
backwards.  So the value of the level with these curves is its value with the circles of the
node.

## Main results

* `HandleCalculus.HasPairValue.of_coordFraming`: framings read in coordinates about loops.
* `HandleCalculus.exists_curveCoordinates`: coordinates about a curve of the last colour.
* `HandleCalculus.exists_tubeBands_of_normalDirections`: tubes about the curves, off the surface.
* `HandleCalculus.IsDiagramField.exists_tubeBands`: the tubes of the node of a diagram field.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Topology
open scoped Manifold ContDiff Real
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold differential qdim)

namespace HandleCalculus

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Generic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {I : ModelWithCorners ℝ E' H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] {M : Type} [TopologicalSpace M]
  [ChartedSpace E3 M]

/-- A map with a period has one differential at points a period apart. -/
theorem tangentMap_add_period {F : P → M} (hF : MDifferentiable 𝓘(ℝ, P) (𝓡 3) F) {a : P}
    (hper : ∀ q, F (q + a) = F q) (q v : P) :
    tangentMap 𝓘(ℝ, P) (𝓡 3) F ⟨q + a, v⟩ = tangentMap 𝓘(ℝ, P) (𝓡 3) F ⟨q, v⟩ := by
  refine Bundle.TotalSpace.ext (hper q) (heq_of_eq ?_)
  have hs : HasMFDerivAt 𝓘(ℝ, P) 𝓘(ℝ, P) (fun x : P => x + a) q (ContinuousLinearMap.id ℝ P) :=
    ((hasFDerivAt_id q).add_const a).hasMFDerivAt
  have hc := (hF (q + a)).hasMFDerivAt.comp q hs
  rw [show F ∘ (fun x => x + a) = F from funext hper] at hc
  exact (DFunLike.congr_fun hc.mfderiv v).symm

/-- The velocity of the loop under a band which runs in a parametrised set. -/
theorem bandVelocity_eq {T : ℝ → TangentBundle (𝓡 3) M} {F : P → M} {γ : ℝ → P} {γ' : P} {t : ℝ}
    (hF : MDifferentiableAt 𝓘(ℝ, P) (𝓡 3) F (γ t)) (hγ : HasDerivAt γ γ' t)
    (hT : ∀ s, (T s).proj = F (γ s)) :
    bandVelocity T t = differential 𝓘(ℝ, P) (𝓡 3) F (γ t) γ' := by
  unfold bandVelocity differential
  rw [show (fun s => (T s).proj) = F ∘ γ from funext hT,
    (hF.hasMFDerivAt.comp t hγ.hasFDerivAt.hasMFDerivAt).mfderiv]
  exact congrArg (mfderiv 𝓘(ℝ, P) (𝓡 3) F (γ t)) (one_smul ℝ γ')

variable [IsManifold (𝓡 3) ∞ M]

/-- Vectors moving smoothly in a normed space go to smoothly moving vectors. -/
theorem contMDiff_tangentMap_pair {F : P → M} (hF : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ F) {a b : Q → P}
    (ha : ContMDiff I 𝓘(ℝ, P) ∞ a) (hb : ContMDiff I 𝓘(ℝ, P) ∞ b) :
    ContMDiff I (𝓡 3).tangent ∞ fun q => tangentMap 𝓘(ℝ, P) (𝓡 3) F ⟨a q, b q⟩ := by
  have h' : ContMDiff I (𝓘(ℝ, P).prod 𝓘(ℝ, P)) ∞ fun q => (a q, b q) := ha.prodMk hb
  rw [chartedSpaceSelf_prod] at h'
  exact (hF.contMDiff_tangentMap (m := ∞) le_rfl).comp
    ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, P)) (n := ∞)).comp h')

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth map of the plane is smooth on the product of two lines. -/
theorem contMDiff_of_contDiff_plane {f : ℝ × ℝ → P} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, P) ∞ f := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hf.contMDiff

end Generic

/-- A map of period one in the first of three coordinates has every integer as a period. -/
theorem apply_add_int_fst {α : Type*} {E : ℝ × ℝ × ℝ → α} (hE : ∀ q, E (q + (1, 0, 0)) = E q)
    (n : ℤ) (q : ℝ × ℝ × ℝ) : E (q + ((n : ℝ), 0, 0)) = E q := by
  have hp : Periodic (fun s : ℝ => E (s, q.2)) 1 := fun s => by
    simpa [Prod.mk_zero_zero] using hE (s, q.2)
  simpa [Prod.add_def] using hp.int_mul n q.1

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep] {Y : ClosedOrientedManifold 3}

variable {m : ℕ} {B B' : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier}
  {W : Fin m → SimpleClass C → k} {z : k}

/-- Loops along the first axis of coordinates keep their value when their framings move, read in
the coordinates, without meeting that axis. -/
theorem HasPairValue.of_coordFraming (h : HasPairValue Y B W z)
    (E : Fin m → ℝ × ℝ × ℝ → Y.carrier) (hE : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (E i))
    (hEi : ∀ i q, Injective (differential 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) q))
    (hEp : ∀ i q, E i (q + (1, 0, 0)) = E i q) (g : Fin m → ℝ → ℝ)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hg0 : ∀ i t, deriv (g i) t ≠ 0) (d : Fin m → ℤ)
    (hgd : ∀ i t, g i (t + 1) = g i t + d i) (v : ℝ → Fin m → ℝ → ℝ × ℝ × ℝ)
    (hv : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => v q.1 i q.2) (hvp : ∀ u i, Periodic (v u i) 1)
    (hvn : ∀ u i t, (v u i t).2 ≠ 0)
    (h0 : ∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) ⟨(g i t, 0, 0), v 0 i t⟩ = B i t)
    (h1 : ∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) ⟨(g i t, 0, 0), v 1 i t⟩ = B' i t) :
    HasPairValue Y B' W z := by
  refine h.of_framingHomotopy
    (fun u i t => tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) ⟨(g i t, 0, 0), v u i t⟩)
    (fun i => contMDiff_tangentMap_pair (hE i)
      (contMDiff_of_contDiff_plane (((hg i).comp contDiff_snd).prodMk contDiff_const))
      (contMDiff_of_contDiff_plane (hv i)))
    (fun u i t => ?_) (fun u i t => (congrArg Bundle.TotalSpace.proj (h0 i t) :)) (fun u i t => ?_)
    h0 h1
  · dsimp only
    rw [hgd, hvp u i, show ((g i t + (d i : ℝ), 0, 0) : ℝ × ℝ × ℝ) =
      (g i t, 0, 0) + ((d i : ℝ), 0, 0) by simp]
    exact tangentMap_add_period ((hE i).mdifferentiable (by simp))
      (fun q => apply_add_int_fst (hEp i) (d i) q) _ _
  · have hγ : HasDerivAt (fun s => ((g i s, 0, 0) : ℝ × ℝ × ℝ)) (deriv (g i) t, 0, 0) t :=
      ((hg i).differentiable (by simp) t).hasDerivAt.prodMk (hasDerivAt_const t ((0, 0) : ℝ × ℝ))
    rw [bandVelocity_eq (T := B i) ((hE i).mdifferentiableAt (by simp)) hγ
      fun s => (congrArg Bundle.TotalSpace.proj (h0 i s)).symm]
    set D : ℝ × ℝ × ℝ →L[ℝ] E3 := differential 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) (g i t, 0, 0)
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have e : a • ((deriv (g i) t, 0, 0) : ℝ × ℝ × ℝ) + b • v u i t = 0 := hEi i _ <| by
      show D _ = D 0
      rw [map_add, map_smul, map_smul, map_zero]
      exact hab
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have hb : b = 0 :=
      (smul_eq_zero.1 (by simpa [Prod.mk_zero_zero] using e2)).resolve_right (hvn u i t)
    refine ⟨?_, hb⟩
    simpa [hb, hg0 i t] using e1

variable {T : Trisection.Diagram}
  {c₀ : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier}

omit [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep] in
/-- Coordinates about a curve of the last colour: along the curve, across it in the surface and
across the surface. -/
theorem exists_curveCoordinates (hco : IsOpenEmbedding c₀)
    (hcl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ c₀) (l : Fin T.genus) :
    ∃ E : ℝ × ℝ × ℝ → Y.carrier, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ E ∧
      (∀ q, Bijective (differential 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) E q)) ∧
      (∀ q, E (q + (1, 0, 0)) = E q) ∧
      (∀ s, E (s, 0, 0) = c₀ (T.curve 2 l (Circle.exp (2 * π * s)), 0)) ∧
      (∀ s, tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) E ⟨(s, 0, 0), (0, 0, 1)⟩ = kappaBand c₀ l s) ∧
      ∀ s (a : ℝ × ℝ × ℝ), a.2.2 = 0 → ∃ b : EuclideanSpace ℝ (Fin 2),
        differential 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) E (s, 0, 0) a =
          differential (𝓡 2) (𝓡 3) (fun x => c₀ (x, 0))
            (T.curve 2 l (Circle.exp (2 * π * s))) b := by
  have : T2Space T.surface.carrier :=
    (hco.isEmbedding.comp (isEmbedding_prodMkLeft (0 : EuclideanSpace ℝ (Fin 1)))).t2Space
  obtain ⟨e, he, hcore⟩ := Canon.exists_annularBand T.surface.orientation.toOther
    (Canon.SimpleClosedCurve.ofCircle (T.curve 2 l)
      (T.isSmoothEmbedding 2 l))
  let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  set Q : ℝ × ℝ × ℝ → T.surface.carrier × EuclideanSpace ℝ (Fin 1) := fun q => (e (A q), L q)
  have hQ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod (𝓡 1)) ∞ Q :=
    (he.contMDiff.comp A.contMDiff).prodMk L.contMDiff
  have hQd : ∀ q, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod (𝓡 1)) Q q
      (((differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (A q)).comp A).prod L) := fun q =>
    (((he.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).comp q
      A.hasFDerivAt.hasMFDerivAt).prodMk L.hasFDerivAt.hasMFDerivAt
  have hEd : ∀ q a, differential 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (c₀ ∘ Q) q a =
      differential ((𝓡 2).prod (𝓡 1)) (𝓡 3) c₀ (Q q)
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (A q) (A a), L a) := fun q a => by
    unfold differential
    rw [(((hcl (Q q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q (hQd q)).mfderiv]
    rfl
  have hbase : ∀ s, c₀ (Q (s, 0, 0)) = c₀ (T.curve 2 l (Circle.exp (2 * π * s)), 0) := fun s => by
    show c₀ (e (s, 0), (0 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = _
    rw [hcore, zero_smul]
    rfl
  refine ⟨c₀ ∘ Q, hcl.contMDiff.comp hQ, fun q => ?_, fun q => ?_, hbase, fun s => ?_,
    fun s a ha => ?_⟩
  · have hinj : Injective (differential 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (c₀ ∘ Q) q) := by
      intro a b hab
      rw [hEd, hEd] at hab
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1
        ((Canon.bijective_differential (hcl (Q q)) (by simp)).1 hab)
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 ((he.bijective_mfderiv (A q)).1 h1)
      refine Prod.ext h3 (Prod.ext h4 ?_)
      simpa [L] using congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (c₀ ∘ Q) q).toLinearMap) (by simp)).1 hinj⟩
  · show c₀ (e (A (q + (1, 0, 0))), L (q + (1, 0, 0))) = c₀ (e (A q), L q)
    simp [A, L, Prod.add_def, he.periodic]
  · refine Bundle.TotalSpace.ext (hbase s) (heq_of_eq ?_)
    show differential 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (c₀ ∘ Q) (s, 0, 0) (0, 0, 1) =
      differential ((𝓡 2).prod (𝓡 1)) (𝓡 3) c₀ (T.curve 2 l (Circle.exp (2 * π * s)), 0)
        (0, EuclideanSpace.single 0 1)
    have key : ∀ z, z = (T.curve 2 l (Circle.exp (2 * π * s)), (0 : EuclideanSpace ℝ (Fin 1))) →
        differential ((𝓡 2).prod (𝓡 1)) (𝓡 3) c₀ z
          ((0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 1) =
        differential ((𝓡 2).prod (𝓡 1)) (𝓡 3) c₀ (T.curve 2 l (Circle.exp (2 * π * s)), 0)
          (0, EuclideanSpace.single 0 1) := by
      rintro z rfl
      rfl
    rw [hEd]
    refine Eq.trans ?_ (key _ (hco.injective (hbase s)))
    simp [A, L, Prod.mk_zero_zero]
  · refine ⟨differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (A (s, 0, 0)) (A a), ?_⟩
    set x := T.curve 2 l (Circle.exp (2 * π * s))
    have hι : HasMFDerivAt (𝓡 2) ((𝓡 2).prod (𝓡 1))
        (fun y : T.surface.carrier => (y, (0 : EuclideanSpace ℝ (Fin 1)))) x
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0) :=
      (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const (0 : EuclideanSpace ℝ (Fin 1)) x)
    have h0 : L a = 0 := by
      show a.2.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = 0
      rw [ha, zero_smul]
    have hC : ∀ z b, z = (x, (0 : EuclideanSpace ℝ (Fin 1))) →
        differential ((𝓡 2).prod (𝓡 1)) (𝓡 3) c₀ z (b, 0) =
          differential (𝓡 2) (𝓡 3) (fun y => c₀ (y, 0)) x b := by
      rintro z b rfl
      unfold differential
      rw [show (fun y => c₀ (y, 0)) = c₀ ∘ fun y => (y, 0) from rfl,
        (((hcl (x, 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x hι).mfderiv]
      rfl
    rw [hEd, h0]
    exact hC _ _ (hco.injective (hbase s))

variable {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier}

/-- **Tubes about the curves.**  Where the tubes of a node are about the curves of the last colour
and leave the surface in some direction, the values of the level with these curves framed by the
normal of the surface are values of the level with the circles of the node. -/
theorem exists_tubeBands_of_normalDirections {N : Cerf.Node X.carrier} (hN : N.IsRegular)
    (σ : Fin N.count ≃ Fin T.genus)
    (hcirc : ∀ i, (∀ s, ∃ x ∈ range (T.curve 2 (σ i)), Φ (x, 0) = N.tube i (s, 0)) ∧
      ∃ ξ : ℂ, ξ ≠ 0 ∧ ∀ s x v, Φ (x, 0) = N.tube i (s, 0) →
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (N.tube i) (s, 0) ((0 : ℝ), ξ) ≠
          mfderiv (𝓡 2) (𝓡 4) (fun y => Φ (y, 0)) x v)
    {j : Y.carrier → X.carrier} (hj : IsLevelCopy N X.orientation Y j)
    (hco : IsOpenEmbedding c₀) (hcl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ c₀)
    (hjc : ∀ x, j (c₀ (x, 0)) = Φ (x, 0)) {u : SimpleClass C → k}
    (t : SimpleClass C ≃ SimpleClass C) (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C)))
    (hv : ∀ s, qdim k (t s).rep = qdim k s.rep) (hu : ∀ s, u (t s) = u s) :
    ∃ B : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier,
      (∀ i s, tangentMap (𝓡 3) (𝓡 4) j (B i s) = nodeBand N i s) ∧
      ∀ z, HasPairValue Y (kappaBand c₀) (fun _ => u) z → HasPairValue Y B (fun _ => u) z := by
  have : T2Space T.surface.carrier :=
    (hco.isEmbedding.comp (isEmbedding_prodMkLeft (0 : EuclideanSpace ℝ (Fin 1)))).t2Space
  -- the lifted tubes
  have hts : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (N.tube i) := fun i => by
    have hs := hN.isTubeSystem.contMDiff i
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hs
  choose S hS hjS using fun i => hj.exists_lift hN (hts i) (hN.isTubeSystem.mem i)
  have hSd : ∀ i q, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i) q := fun i q =>
    (hS i).mdifferentiableAt (by simp)
  have hjd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 4) j y := fun y => hj.1.mdifferentiableAt (by simp)
  have htd : ∀ i q a, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (N.tube i) q a =
      mfderiv (𝓡 3) (𝓡 4) j (S i q) (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i) q a) := fun i q a => by
    rw [show N.tube i = j ∘ S i from (funext (hjS i)).symm, mfderiv_comp q (hjd _) (hSd i q)]
    rfl
  have hSi : ∀ i q, Injective (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i) q) := fun i q a b hab => by
    have hti := hN.isTubeSystem.mfderiv_injective i q
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hti
    exact hti ((htd i q a).trans ((congrArg (mfderiv (𝓡 3) (𝓡 4) j (S i q)) hab).trans
      (htd i q b).symm))
  have hSp : ∀ i q, S i (q + (2 * π, 0)) = S i q := fun i q => hj.2.1.injective (by
    rw [hjS, hjS, show q + (2 * π, (0 : ℂ)) = (q.1 + 2 * π, q.2) by simp [Prod.add_def],
      hN.isTubeSystem.periodic])
  -- the coordinates about the curves
  choose E hE hEb hEp hE0 hEk hEs using fun i => exists_curveCoordinates hco hcl (σ i)
  have hEi : ∀ i q, Injective (differential 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) q) := fun i q => (hEb i q).1
  have hγ : ∀ l (s s' : ℝ), T.curve 2 l (Circle.exp (2 * π * s)) =
      T.curve 2 l (Circle.exp (2 * π * s')) → ∃ n : ℤ, s' = s + n := fun l s s' hs =>
    Canon.SimpleClosedCurve.circleExp_two_pi_injective_mod
      ((T.isSmoothEmbedding 2 l).isEmbedding.injective hs)
  -- the parameters of the cores
  have hre : ∀ i, ∃ (θ : ℝ → ℝ) (d : ℤ), (∀ s, E i (θ s, 0, 0) = S i (2 * π * s, 0)) ∧
      ContDiff ℝ ∞ θ ∧ (d = 1 ∨ d = -1) ∧ (∀ s, 0 < (d : ℝ) * deriv θ s) ∧
      ∀ s, θ (s + 1) = θ s + d := fun i => by
    have hl : ∀ s : ℝ, HasDerivAt (fun s => ((2 * π * s, 0) : ℝ × ℂ)) (2 * π, 0) s := fun s => by
      simpa using ((hasDerivAt_id s).const_mul (2 * π)).prodMk (hasDerivAt_const s (0 : ℂ))
    have hx : ∀ s : ℝ, HasDerivAt (fun s => ((s, 0, 0) : ℝ × ℝ × ℝ)) (1, 0, 0) s := fun s =>
      (hasDerivAt_id s).prodMk (hasDerivAt_const s ((0, 0) : ℝ × ℝ))
    have hvel : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (G : P → Y.carrier)
        (γ : ℝ → P) (γ' : P) (s : ℝ), MDifferentiableAt 𝓘(ℝ, P) (𝓡 3) G (γ s) →
        Injective (differential 𝓘(ℝ, P) (𝓡 3) G (γ s)) → HasDerivAt γ γ' s → γ' ≠ 0 →
        Canon.curveVelocity (𝓡 3) (G ∘ γ) s ≠ 0 := by
      intro P _ _ G γ γ' s hG hi hγ' hne h0
      refine hne (hi (Eq.trans ?_ (map_zero _).symm))
      refine Eq.trans ?_ h0
      unfold Canon.curveVelocity differential
      rw [(hG.hasMFDerivAt.comp s hγ'.hasFDerivAt.hasMFDerivAt).mfderiv]
      exact (congrArg (mfderiv 𝓘(ℝ, P) (𝓡 3) G (γ s)) (one_smul ℝ γ')).symm
    obtain ⟨θ, d, h1, h2, h3, h4⟩ := Canon.exists_reparam_of_range_subset (I := 𝓡 3)
      (γ := S i ∘ fun s : ℝ => ((2 * π * s, 0) : ℝ × ℂ))
      (γ' := E i ∘ fun s : ℝ => ((s, 0, 0) : ℝ × ℝ × ℝ))
      ((hS i).comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const).contMDiff)
      ((hE i).comp (contDiff_id.prodMk contDiff_const).contMDiff)
      (fun s => by
        show S i (2 * π * (s + 1), 0) = S i (2 * π * s, 0)
        rw [← hSp i (2 * π * s, 0)]
        congr 1
        simp [Prod.add_def, mul_add])
      (fun s => by
        show E i (s + 1, 0, 0) = E i (s, 0, 0)
        rw [← hEp i (s, 0, 0)]
        simp [Prod.add_def])
      (fun s => hvel (S i) _ _ s (hSd i _) (hSi i _) (hl s) (by simp [Real.pi_ne_zero]))
      (fun s => hvel (E i) _ _ s ((hE i).mdifferentiableAt (by simp)) (hEi i _) (hx s) (by simp))
      (fun s s' hs => by
        have hs' : N.tube i (2 * π * s, 0) = N.tube i (2 * π * s', 0) := by
          rw [← hjS, ← hjS]
          exact congrArg j hs
        obtain ⟨-, -, n, hn⟩ := hN.isTubeSystem.injective i i _ _ 0 0 hs'
        exact ⟨-n, by push_cast; nlinarith [Real.pi_pos]⟩)
      (fun s s' hs => hγ (σ i) s s' (by
        have hs' : E i (s, 0, 0) = E i (s', 0, 0) := hs
        rw [hE0, hE0] at hs'
        exact congrArg Prod.fst (hco.injective hs')))
      (by
        rintro _ ⟨s, rfl⟩
        obtain ⟨x, ⟨w, rfl⟩, hx⟩ := (hcirc i).1 (2 * π * s)
        refine ⟨Complex.arg w / (2 * π), hj.2.1.injective ?_⟩
        show j (E i (_, 0, 0)) = j (S i (2 * π * s, 0))
        rw [hE0, hjc, hjS, ← hx, mul_div_cancel₀ _ (by positivity), Circle.exp_arg])
    rcases h3 with ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩
    · exact ⟨θ, 1, h1, h2, Or.inl rfl, fun s => by simpa using hpos s, fun s => by simpa using h4 s⟩
    · exact ⟨θ, -1, h1, h2, Or.inr rfl, fun s => by simpa using hneg s,
        fun s => by simpa [sub_eq_add_neg] using h4 s⟩
  choose θ d hθE hθs hd hθd hθp using hre
  have hdd : ∀ i, (d i : ℝ) * d i = 1 := fun i => by rcases hd i with e | e <;> simp [e]
  have hθ0 : ∀ i s, deriv (θ i) s ≠ 0 := fun i s h0 => by
    have h := hθd i s
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  -- the directions off the surface in the coordinates
  choose ξ hξ0 hξ using fun i => (hcirc i).2
  choose v hvS using fun i s => (hEb i (θ i s, 0, 0)).2
    (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i) (2 * π * s, 0) ((0 : ℝ), ξ i))
  have hvn : ∀ i s, (v i s).2.2 ≠ 0 := fun i s h0 => by
    obtain ⟨b, hb⟩ := hEs i (θ i s) (v i s) h0
    rw [hvS] at hb
    set x := T.curve 2 (σ i) (Circle.exp (2 * π * θ i s))
    have hbase : c₀ (x, 0) = S i (2 * π * s, 0) := (hE0 i _).symm.trans (hθE i s)
    refine hξ i (2 * π * s) x b (by rw [← hjc, hbase, hjS]) ?_
    have hC : MDifferentiableAt (𝓡 2) (𝓡 3) (fun y : T.surface.carrier => c₀ (y, 0)) x :=
      (hcl.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    refine ((htd i _ _).trans (congrArg (mfderiv (𝓡 3) (𝓡 4) j _) hb)).trans ?_
    rw [show (fun y : T.surface.carrier => Φ (y, 0)) = j ∘ fun y => c₀ (y, 0) from
      funext fun y => (hjc y).symm, mfderiv_comp x (hjd _) hC, ← hbase]
    rfl
  have hvs : ∀ i, ContDiff ℝ ∞ (v i) := fun i => by
    refine contDiff_iff_contDiffAt.2 fun s₀ => ?_
    have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (E i) (θ i s₀, 0, 0) :=
      Canon.isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
        BoundarylessManifold.isInteriorPoint univ_mem (hE i).contMDiffOn (hEb i _)
    set L := hl.localInverse
    have hLS : ContDiffAt ℝ ∞ (L ∘ S i) (2 * π * s₀, 0) := by
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ ?_ (hS i _))
      rw [← hθE]
      exact hl.contmdiffOn_localInverse.contMDiffAt
        (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)
    refine (((hLS.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((0 : ℝ), ξ i)))).comp s₀
        (f := fun s => ((2 * π * s, 0) : ℝ × ℂ))
        ((contDiff_const.mul contDiff_id).prodMk contDiff_const).contDiffAt
          ).congr_of_eventuallyEq ?_
    have hq : Continuous fun s => ((θ i s, 0, 0) : ℝ × ℝ × ℝ) :=
      (hθs i).continuous.prodMk continuous_const
    filter_upwards [(hq.tendsto s₀).eventually hl.localInverse_eventuallyEq_left.eventuallyEq_nhds,
      (hq.tendsto s₀).eventually (hl.contMDiffAt.continuousAt.preimage_mem_nhds
        (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source))] with s hs hss
    show v i s = fderiv ℝ (L ∘ S i) (2 * π * s, 0) ((0 : ℝ), ξ i)
    have hLd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) L (E i (θ i s, 0, 0)) :=
      (hl.contmdiffOn_localInverse.contMDiffAt
        (hl.localInverse_open_source.mem_nhds hss)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (θ i s, (0 : ℝ), (0 : ℝ)) hLd ((hE i).mdifferentiableAt (by simp))
    rw [hs.mfderiv_eq, mfderiv_id] at h1
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ (hθE i s ▸ hLd) (hSd i _)]
    refine (DFunLike.congr_fun h1 (v i s)).trans ?_
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) L (E i (θ i s, 0, 0))
        (differential 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) (θ i s, 0, 0) (v i s)) =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) L (S i (2 * π * s, 0))
        (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i) (2 * π * s, 0) ((0 : ℝ), ξ i))
    rw [hvS, hθE]
  have hSper : ∀ i s (w : ℝ × ℂ),
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i) ⟨(2 * π * (s + 1), 0), w⟩ =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i) ⟨(2 * π * s, 0), w⟩ := fun i s w => by
    rw [show ((2 * π * (s + 1), 0) : ℝ × ℂ) = (2 * π * s, 0) + (2 * π, 0) by simp [mul_add]]
    exact tangentMap_add_period (fun q => hSd i q) (hSp i) _ _
  have hES : ∀ i s, tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) ⟨(θ i s, 0, 0), v i s⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i) ⟨(2 * π * s, 0), ((0 : ℝ), ξ i)⟩ := fun i s =>
    Bundle.TotalSpace.ext (hθE i s) (heq_of_eq (hvS i s))
  have hvp : ∀ i, Periodic (v i) 1 := fun i s => hEi i (θ i s, 0, 0) <| by
    have h1 := hES i (s + 1)
    rw [hθp,
      show ((θ i s + (d i : ℝ), 0, 0) : ℝ × ℝ × ℝ) = (θ i s, 0, 0) + ((d i : ℝ), 0, 0) by simp,
      tangentMap_add_period ((hE i).mdifferentiable (by simp)) (apply_add_int_fst (hEp i) (d i)),
      hSper, ← hES] at h1
    exact eq_of_heq (Bundle.TotalSpace.mk.inj h1).2
  -- the sides of the surface to which they point
  set κ : Fin N.count → ℝ := fun i => if 0 < (v i 0).2.2 then 0 else 1
  set ε : Fin N.count → ℝ := fun i => if 0 < (v i 0).2.2 then 1 else -1
  have hεpos : ∀ i s, 0 < ε i * (v i s).2.2 := fun i s => by
    have hf : Continuous fun s => ε i * (v i s).2.2 :=
      continuous_const.mul (continuous_snd.comp (continuous_snd.comp (hvs i).continuous))
    have hne : ∀ s, ε i * (v i s).2.2 ≠ 0 := fun s =>
      mul_ne_zero (by simp only [ε]; split_ifs <;> norm_num) (hvn i s)
    have h0 : 0 < ε i * (v i 0).2.2 := by
      simp only [ε]
      split_ifs with h
      · simpa using h
      · have := lt_of_le_of_ne (not_lt.1 h) (hvn i 0)
        linarith
    by_contra hle
    obtain ⟨s', hs'⟩ := intermediate_value_univ s 0 hf ⟨not_lt.1 hle, h0.le⟩
    exact hne s' hs'
  refine ⟨fun i s => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i) ⟨(2 * π * s, 0), ((0 : ℝ), (1 : ℂ))⟩,
    fun i s => ?_, fun z₀ hz₀ => ?_⟩
  · rw [← tangentMap_comp_at _ (hjd _) (hSd i _), show j ∘ S i = N.tube i from funext (hjS i)]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (N.tube i) (2 * π * s, 0) ((0 : ℝ), (1 : ℂ)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (N.tube i) (2 * π * s, 0) ((0 : ℝ), (1 : ℂ))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  -- the curves of the diagram
  have h0 : HasPairValue Y
      (fun i s => tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) ⟨(s, 0, 0), (0, 0, 1)⟩) (fun _ => u)
      z₀ := by
    obtain ⟨F, K, e, ⟨hdisj, τ', ψ', σ', hτ', g, hK⟩, rfl⟩ := hz₀
    exact ⟨F, K, σ.trans e,
      ⟨hdisj, τ', ψ', σ', hτ', g, fun i s => (hK (σ i) s).trans (hEk i s).symm⟩, rfl⟩
  -- run in the direction of the tubes
  have h1 := h0.of_reparam (fun _ => 0) (fun i => (d i : ℝ))
    (fun i => by rcases hd i with e | e <;> simp [e]) t ht hv fun _ => hu
  -- moved to the parameters of the tubes
  have h2 : HasPairValue Y
      (fun i s => tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) ⟨(θ i s, 0, 0), (0, 0, 1)⟩)
      (fun _ => u) z₀ := by
    set g : ℝ → Fin N.count → ℝ → ℝ :=
      fun q i s => (1 - q) * (0 + (d i : ℝ) * s) + q * θ i s
    have hgs : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => g x.1 i x.2 := fun i =>
      ((contDiff_const.sub contDiff_fst).mul
        (contDiff_const.add (contDiff_const.mul contDiff_snd))).add
          (contDiff_fst.mul ((hθs i).comp contDiff_snd))
    have hgd : ∀ q i s, HasDerivAt (g q i) ((1 - q) * d i + q * deriv (θ i) s) s := fun q i s =>
      (((((hasDerivAt_id s).const_mul (d i : ℝ)).const_add 0).const_mul (1 - q)).add
        (((hθs i).differentiable (by simp) s).hasDerivAt.const_mul q)).congr_deriv (by simp)
    have hgp : ∀ q i s, g q i (s + 1) = g q i s + d i := fun q i s => by
      simp only [g, hθp]
      ring
    have hgn : ∀ q i (n : ℤ) s, g q i (s + n) = g q i s + d i * n := fun q i n s => by
      have hp' : Periodic (fun s => g q i s - d i * s) 1 := fun s => by
        show g q i (s + 1) - _ = _
        rw [hgp]
        ring
      have hh := hp'.int_mul n s
      simp only [mul_one] at hh
      linarith
    have hpos : ∀ q ∈ Icc (0 : ℝ) 1, ∀ i s,
        0 < (d i : ℝ) * ((1 - q) * d i + q * deriv (θ i) s) := by
      intro q hq i s
      rw [show (d i : ℝ) * ((1 - q) * d i + q * deriv (θ i) s) =
        (1 - q) * ((d i : ℝ) * d i) + q * ((d i : ℝ) * deriv (θ i) s) by ring, hdd, mul_one]
      rcases hq.1.eq_or_lt with hq0 | hq0
      · rw [← hq0]
        norm_num
      · exact add_pos_of_nonneg_of_pos (by linarith [hq.2]) (mul_pos hq0 (hθd i s))
    refine h1.of_bandHomotopy
      (fun q i s => tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) ⟨(g q i s, 0, 0), (0, 0, 1)⟩)
      (fun i => contMDiff_tangentMap_pair (hE i)
        (contMDiff_of_contDiff_plane ((hgs i).prodMk contDiff_const)) contMDiff_const)
      (fun q hq i s => ?_) (fun q hq i l s s' hss => ?_) (fun q hq i s => ?_)
      (fun i s => ?_) fun i s => ?_
    · dsimp only
      rw [hgp, show ((g q i s + (d i : ℝ), 0, 0) : ℝ × ℝ × ℝ) =
        (g q i s, 0, 0) + ((d i : ℝ), 0, 0) by simp]
      exact tangentMap_add_period ((hE i).mdifferentiable (by simp))
        (apply_add_int_fst (hEp i) (d i)) _ _
    · have hss' : E i (g q i s, 0, 0) = E l (g q l s', 0, 0) := hss
      rw [hE0, hE0] at hss'
      have hx := congrArg Prod.fst (hco.injective hss')
      have hil : i = l := by
        by_contra hil
        exact disjoint_left.1 ((curve_two_cutSystem T).1 fun e => hil (σ.injective e))
          ⟨_, rfl⟩ ⟨_, hx.symm⟩
      subst hil
      obtain ⟨n, hn⟩ := hγ _ _ _ hx
      refine ⟨rfl, -((d i) * n), ?_⟩
      have hmono : StrictMono fun s => (d i : ℝ) * g q i s := strictMono_of_deriv_pos fun x => by
        rw [((hgd q i x).const_mul (d i : ℝ)).deriv]
        exact hpos q hq i x
      refine hmono.injective (congrArg ((d i : ℝ) * ·) ?_)
      rw [hgn, hn]
      push_cast
      linear_combination (n : ℝ) * hdd i
    · have hγ' : HasDerivAt (fun s => ((g q i s, 0, 0) : ℝ × ℝ × ℝ))
          ((1 - q) * d i + q * deriv (θ i) s, 0, 0) s :=
        (hgd q i s).prodMk (hasDerivAt_const s ((0, 0) : ℝ × ℝ))
      rw [bandVelocity_eq (F := E i) ((hE i).mdifferentiableAt (by simp)) hγ' fun _ => rfl]
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      set D : ℝ × ℝ × ℝ →L[ℝ] E3 := differential 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) (g q i s, 0, 0)
      have e : a • (((1 - q) * d i + q * deriv (θ i) s, 0, 0) : ℝ × ℝ × ℝ) +
          b • ((0, 0, 1) : ℝ × ℝ × ℝ) = 0 :=
        hEi i _ <| by
          show D _ = D 0
          rw [map_add, map_smul, map_smul, map_zero]
          exact hab
      simp only [Prod.ext_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero,
        mul_one, zero_add, Prod.fst_zero, Prod.snd_zero] at e
      refine ⟨(mul_eq_zero.1 e.1).resolve_right fun h0 => ?_, e.2.2⟩
      have := hpos q hq i s
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
    · exact congrArg (fun x : ℝ => tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) ⟨(x, 0, 0), (0, 0, 1)⟩)
        (by simp [g])
    · exact congrArg (fun x : ℝ => tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) ⟨(x, 0, 0), (0, 0, 1)⟩)
        (by simp [g])
  -- turned to the side of the tubes
  have h3 : HasPairValue Y
      (fun i s => tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (E i) ⟨(θ i s, 0, 0), (0, 0, ε i)⟩)
      (fun _ => u) z₀ := by
    refine h2.of_coordFraming E hE hEi hEp θ hθs hθ0 d hθp
      (fun q i _ => (0, Real.sin (π * (q * κ i)), Real.cos (π * (q * κ i))))
      (fun i => ?_) (fun q i s => rfl) (fun q i s e => ?_) (fun i s => by simp) fun i s => ?_
    · exact contDiff_const.prodMk ((contDiff_const.mul (contDiff_fst.mul contDiff_const)).sin.prodMk
        (contDiff_const.mul (contDiff_fst.mul contDiff_const)).cos)
    · have hsq := Real.sin_sq_add_cos_sq (π * (q * κ i))
      rw [show Real.sin (π * (q * κ i)) = 0 from congrArg Prod.fst e,
        show Real.cos (π * (q * κ i)) = 0 from congrArg Prod.snd e] at hsq
      norm_num at hsq
    · simp only [κ, ε]
      split_ifs <;> simp
  -- leaned to the direction off the surface
  have h4 : HasPairValue Y
      (fun i s => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i) ⟨(2 * π * s, 0), ((0 : ℝ), ξ i)⟩)
      (fun _ => u) z₀ := by
    refine h3.of_coordFraming E hE hEi hEp θ hθs hθ0 d hθp
      (fun q i s => Real.smoothTransition q • v i s + (1 - Real.smoothTransition q) • (0, 0, ε i))
      (fun i => ?_) (fun q i s => ?_) (fun q i s e => ?_) (fun i s => ?_) fun i s => ?_
    · exact ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        ((hvs i).comp contDiff_snd)).add
          ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
            contDiff_const)
    · dsimp only
      rw [hvp i]
    · have e2 := congrArg Prod.snd e
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul] at e2
      have hε : ε i * ε i = 1 := by simp only [ε]; split_ifs <;> norm_num
      have hst0 := Real.smoothTransition.nonneg q
      have hst1 := Real.smoothTransition.le_one q
      have : Real.smoothTransition q * (ε i * (v i s).2.2) + (1 - Real.smoothTransition q) = 0 := by
        linear_combination ε i * e2 - (1 - Real.smoothTransition q) * hε
      rcases hst0.eq_or_lt with h0 | h0
      · rw [← h0] at this
        norm_num at this
      · nlinarith [mul_pos h0 (hεpos i s)]
    · simp
    · simpa using hES i s
  -- turned to the framing of the tubes
  refine h4.of_framingHomotopy
    (fun q i s => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i)
      ⟨(2 * π * s, 0), ((0 : ℝ), Complex.exp ((1 - q) • Complex.log (ξ i)))⟩)
    (fun i => contMDiff_tangentMap_pair (hS i) (contMDiff_of_contDiff_plane
      ((contDiff_const.mul contDiff_snd).prodMk contDiff_const)) (contMDiff_of_contDiff_plane
        (contDiff_const.prodMk (((contDiff_const.sub contDiff_fst).smul contDiff_const).cexp))))
    (fun q i s => hSper i s _) (fun q i s => rfl) (fun q i s => ?_)
    (fun i s => by simp [Complex.exp_log (hξ0 i)]) fun i s => by simp
  have hl : HasDerivAt (fun s => ((2 * π * s, 0) : ℝ × ℂ)) (2 * π, 0) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * π)).prodMk (hasDerivAt_const s (0 : ℂ))
  rw [bandVelocity_eq (F := S i) (hSd i _) hl fun _ => rfl]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  set D : ℝ × ℂ →L[ℝ] E3 := differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i) (2 * π * s, 0)
  have e : a • ((2 * π, 0) : ℝ × ℂ) +
      b • ((0 : ℝ), Complex.exp ((1 - q) • Complex.log (ξ i))) = 0 := hSi i _ <| by
    show D _ = D 0
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  simpa [Prod.ext_iff, Real.pi_ne_zero, Complex.exp_ne_zero] using e

/-- **The tubes of the node of a diagram field.** -/
theorem IsDiagramField.exists_tubeBands {piece : Fin 3 → Set X.carrier}
    {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 1)).carrier}
    {A U : Set (PieceSplitting.boundary (T.k 1)).carrier}
    {J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier}
    {ψ : (PieceSplitting.boundary (T.k 1)).carrier → ℝ}
    {V : (PieceSplitting.boundary (T.k 1)).carrier → EuclideanSpace ℝ (Fin 3)}
    {φ : ℝ → (PieceSplitting.boundary (T.k 1)).carrier → (PieceSplitting.boundary (T.k 1)).carrier}
    {p : Fin T.genus → (PieceSplitting.boundary (T.k 1)).carrier}
    {τ : X.carrier → ℝ} {Z : X.carrier → EuclideanSpace ℝ (Fin 4)}
    {χ : ℝ → X.carrier → X.carrier} (hZ : IsDiagramField T τ A J V p Z χ)
    (h : IsDiagramTube T X Φ piece) (hJ : IsFaceMap T Φ piece c A U J)
    (hV : IsFaceField T c A ψ V φ p) {N : Cerf.Node X.carrier} (hN : Cerf.IsFieldNode Z χ N)
    (hcut : N.cut = τ)
    (hcirc : ∀ i z, τ z = 0 → (Tendsto (fun s => χ s z) atTop (𝓝 (J (p i))) ↔
      ∃ x ∈ range (T.curve 2 i), Φ (x, 0) = z))
    {j : Y.carrier → X.carrier} (hj : IsLevelCopy N X.orientation Y j)
    (hco : IsOpenEmbedding c₀) (hcl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ c₀)
    (hjc : ∀ x w, j (c₀ (x, w)) = Φ (x, horizontal (shrink 1 w))) {u : SimpleClass C → k}
    (t : SimpleClass C ≃ SimpleClass C) (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C)))
    (hv : ∀ s, qdim k (t s).rep = qdim k s.rep) (hu : ∀ s, u (t s) = u s) :
    ∃ B : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier,
      (∀ i s, tangentMap (𝓡 3) (𝓡 4) j (B i s) = nodeBand N i s) ∧
      ∀ z, HasPairValue Y (kappaBand c₀) (fun _ => u) z → HasPairValue Y B (fun _ => u) z := by
  obtain ⟨σ, hσ⟩ := hZ.exists_tubeCircles h hJ hV hN hcut hcirc
  exact exists_tubeBands_of_normalDirections hN.isRegular σ hσ hj hco hcl
    (fun x => by rw [hjc]; simp [shrink]) t ht hv hu

end HandleCalculus

end
