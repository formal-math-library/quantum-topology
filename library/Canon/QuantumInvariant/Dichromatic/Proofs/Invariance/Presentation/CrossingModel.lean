/-
The round circles beside moved crossings as a model of a link with dots.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Knot.SpherePole
import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.TubeCurvePair
import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LinkSum
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.DotCore
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.RoundCircles

/-!
# A model in space of a link with dots

The components without dots of a link with dots are moved by a family of tubes while the circles
of the dots move off them.  Rotated to have the pole off them, the last circles and the last tubes
are a framed link in space: round circles with framing zero beside the moved components, with the
framings of the tubes.  Up to directions it is a model of the link with dots.

## Main results

* `HandleCalculus.exists_spatialModel_of_crossings`
-/

open scoped Manifold ContDiff Real
open Set Function Metric
open Kirby (secondCoord firstCoord overDisc)
open Canon (SpatialFramedLink SphereThree toSphereThree unitPoint)

noncomputable section

namespace HandleCalculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : E4) 1

private theorem fact_finrank : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

attribute [local instance] fact_finrank

variable {n m k : ℕ} {f : Fin m ↪ Fin n} {a : Fin k ↪ Fin n}
  {K : ℝ → Knot.Link (𝓡 3) S3 m} {γ : ℝ → Fin k → ℂ}

/-- The curves of a smooth family of links and of moving circles off them form one smooth family
of links, numbered by `f` and `a`. -/
private theorem exists_family (hfa : Bijective (Sum.elim f a)) (hK : Knot.Link.IsSmoothFamily K)
    (hγ : ∀ l, ContDiff ℝ ∞ fun u => γ u l) (hγ1 : ∀ u l, ‖γ u l‖ < 1)
    (hγi : ∀ u, Injective (γ u)) (hoff : ∀ u j t l, secondCoord (K u j t : E4) ≠ γ u l) :
    ∃ Λ : ℝ → Knot.Link (𝓡 3) S3 n, Knot.Link.IsSmoothFamily Λ ∧
      (∀ u j t, Λ u (f j) t = K u j t) ∧
      ∀ u l t, (Λ u (a l) t : E4) = overDisc ((Circle.exp t : ℂ), γ u l) := by
  classical
  set g : Fin k → ℝ × ℝ → E4 := fun l p => overDisc ((Circle.exp p.2 : ℂ), γ p.1 l)
  have hg : ∀ l, ContDiff ℝ ∞ (g l) := fun l => contDiff_iff_contDiffAt.2 fun p => by
    refine ContDiffAt.comp (g := overDisc) p
      (Kirby.contDiffAt_overDisc (q := ((Circle.exp p.2 : ℂ), γ p.1 l)) (hγ1 p.1 l)) ?_
    refine ContDiff.contDiffAt (ContDiff.prodMk ?_ ((hγ l).comp contDiff_fst))
    simp only [Circle.coe_exp]
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hgS : ∀ l p, g l p ∈ S3 := fun l p => mem_sphere_zero_iff_norm.2 <|
    (Kirby.norm_overDisc_eq_one_iff (q := ((Circle.exp p.2 : ℂ), _)) (hγ1 p.1 l)).2
      (Circle.norm_coe _)
  set C : ℝ → Fin m ⊕ Fin k → ℝ → S3 := fun u =>
    Sum.elim (fun j => K u j) fun l t => ⟨g l (u, t), hgS l (u, t)⟩
  have hgd : ∀ u l t, deriv (fun s => g l (u, s)) t ≠ 0 := fun u l t h0 => by
    have h1 := ((Kirby.Straightening.contDiff_firstCoord.differentiable (by simp)
      (g l (u, t))).hasFDerivAt.comp_hasDerivAt t
        (((hg l).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt)
    rw [show deriv ((g l) ∘ fun s => (u, id s)) t = 0 from h0, map_zero] at h1
    have h2 : HasDerivAt (fun s : ℝ => ((√(1 - ‖γ u l‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp ((s : ℂ) * Complex.I))
        (((√(1 - ‖γ u l‖ ^ 2) : ℝ) : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)) t := by
      simpa using ((((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).cexp).const_mul
        ((√(1 - ‖γ u l‖ ^ 2) : ℝ) : ℂ)
    have h3 := h2.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp only [comp_apply, id_eq, g, Kirby.firstCoord_overDisc, Circle.coe_exp]))
    have hs : (0 : ℝ) < √(1 - ‖γ u l‖ ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith [norm_nonneg (γ u l), hγ1 u l])
    simp [hs.ne', Complex.exp_ne_zero] at h3
  set e : Fin m ⊕ Fin k ≃ Fin n := Equiv.ofBijective _ hfa
  set Λ : ℝ → Knot.Link (𝓡 3) S3 n := fun u =>
    { isManifold := (K u).isManifold
      t2Space := (K u).t2Space
      toFun := fun i => C u (e.symm i)
      contMDiff' := fun i => by
        rcases e.symm i with j | l
        · exact (K u).contMDiff j
        · exact Manifold.contMDiff_sphere_of_contDiff
            ((hg l).comp (contDiff_const.prodMk contDiff_id)) fun t => hgS l (u, t)
      periodic' := fun i => by
        rcases e.symm i with j | l
        · exact (K u).periodic j
        · exact fun t => Subtype.ext
            (congrArg (fun z : Circle => overDisc ((z : ℂ), γ u l)) (Circle.periodic_exp t) :)
      mfderiv_ne_zero' := fun i t => by
        rcases e.symm i with j | l
        · exact (K u).mfderiv_ne_zero j t
        · exact Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero
            ((Manifold.contMDiff_sphere_of_contDiff
              ((hg l).comp (contDiff_const.prodMk contDiff_id))
                fun s => hgS l (u, s)).mdifferentiableAt (by simp)) (hgd u l t)
      injective' := fun i i' s t h => by
        suffices hh : e.symm i = e.symm i' ∧ ∃ z : ℤ, s - t = z * (2 * π) from
          ⟨e.symm.injective hh.1, hh.2⟩
        revert h
        rcases e.symm i with j | l <;> rcases e.symm i' with j' | l' <;> intro h
        · exact ⟨congrArg Sum.inl ((K u).injective h).1, ((K u).injective h).2⟩
        · refine (hoff u j s l' ?_).elim
          exact congrArg (fun x : S3 => secondCoord (x : E4)) h
        · refine (hoff u j' t l ?_).elim
          exact congrArg (fun x : S3 => secondCoord (x : E4)) h.symm
        · have h' := Kirby.overDisc_injOn
            (q := ((Circle.exp s : ℂ), γ u l)) (q' := ((Circle.exp t : ℂ), γ u l'))
            (hγ1 u l) (congrArg Subtype.val h)
          obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 (Circle.ext (congrArg Prod.fst h'))
          exact ⟨congrArg Sum.inr (hγi u (congrArg Prod.snd h')), z, by rw [hz]; ring⟩ }
  have hΛf : ∀ u j t, Λ u (f j) t = K u j t := fun u j t => by
    show C u (e.symm (f j)) t = _
    rw [show e.symm (f j) = .inl j from (Equiv.symm_apply_eq e).2 rfl]
    rfl
  have hΛa : ∀ u l t, (Λ u (a l) t : E4) = g l (u, t) := fun u l t => by
    show (C u (e.symm (a l)) t : E4) = _
    rw [show e.symm (a l) = .inr l from (Equiv.symm_apply_eq e).2 rfl]
    rfl
  refine ⟨Λ, fun i => ?_, hΛf, hΛa⟩
  obtain ⟨x, rfl⟩ := hfa.surjective i
  rcases x with j | l
  · simp only [Sum.elim_inl, hΛf]
    exact hK j
  · refine (Manifold.contMDiff_sphere_prod_of_contDiff (hg l) (hgS l)).congr fun p => ?_
    exact Subtype.ext (hΛa p.1 l p.2)

/-- A rotated tube off the pole, thinned, is a tube in space with the same linking numbers of the
core pairs and the same first-order framing. -/
private theorem exists_spatial_tube {K : Knot.Link (𝓡 3) S3 m} (P : Knot.Tube K)
    {R : ℝ → E4 ≃ₗᵢ[ℝ] E4} (hR0 : R 0 = LinearIsometryEquiv.refl ℝ E4)
    (hRs : ContDiff ℝ ∞ fun q : ℝ × E4 => R q.1 q.2)
    (hpole : ∀ j t, R 1 (K j t) ≠ SphereThree.northPole.1) :
    ∃ (Q : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (S : Knot.Tube Q),
      Q.toSphere = K.rotate (R 1) ∧
      (∀ j, (S.corePair j).linkingNumber 0 1 = (P.corePair j).sphereLinkingNumber 0 1) ∧
      ∀ j t, fderiv ℝ (fun x => (toSphereThree x : E4)) (Q j t) (fderiv ℝ (S j) (t, 0) (0, 1)) =
        R 1 (fderiv ℝ (fun p => (P j p : E4)) (t, 0) (0, 1)) := by
  have hne : ∀ j t, K.rotate (R 1) j t ≠ Knot.spherePole := fun j t e =>
    hpole j t ((congrArg Subtype.val e).trans (congrArg Subtype.val Knot.spherePole_eq_northPole))
  obtain ⟨Q, hQ, -⟩ := Knot.Link.exists_toSphere_eq (K.rotate (R 1)) hne
  obtain ⟨s, hs, hav⟩ := (P.rotate (R 1)).exists_squeeze_notMem
    (isClosed_singleton (x := Knot.spherePole)) fun j t => hne j t
  let T' : Knot.Tube Q.toSphere := ((P.rotate (R 1)).squeeze s hs).copy _ fun j t => by rw [hQ]
  obtain ⟨S, hS⟩ := Knot.Tube.exists_toSphere_eq T' fun j p e => hav j p e
  have hSp : ∀ j t w, (toSphereThree (S j (t, w)) : E4) =
      R 1 (P j (t, Knot.radialShrink (s j) w)) := fun j t w => by
    rw [Knot.toSphereThree_eq_stereoInv]
    exact congrArg Subtype.val (congrFun (congrFun (congrArg Knot.Tube.toFun hS) j) (t, w))
  refine ⟨Q, S, hQ, fun j => ?_, fun j t => ?_⟩
  · have h1 : ((P.rotate (R 1)).corePair j) = (P.corePair j).rotate (R 1) :=
      Knot.Link.ext fun _ _ => rfl
    have h2 : (T'.corePair j) = ((P.rotate (R 1)).squeeze s hs).corePair j :=
      Knot.Link.ext fun _ _ => rfl
    rw [← Knot.Tube.sphereLinkingNumber_corePair_toSphere, hS, h2,
      ← ((P.rotate (R 1)).corePair_squeeze_isotopicB s hs j).sphereLinkingNumber_eq, h1]
    exact (((P.corePair j).isotopic_rotate_of_path hR0 hRs).sphereLinkingNumber_eq 0 1).symm
  · have hΦ : ContDiff ℝ ∞ fun p => (P j p : E4) :=
      contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (P.contMDiff_self j))
    have hd1 := ((((Kirby.Straightening.contDiff_toSphereThree.comp
      (S.contDiff_apply j)).differentiable (by simp)) (t, 0)).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const 0 t).prodMk (Complex.ofRealCLM.hasDerivAt (x := 0)))
    have hr : HasDerivAt (fun u : ℝ => Knot.radialShrink (s j) (u : ℂ)) 1 0 :=
      ((Knot.hasFDerivAt_radialShrink_zero (s j)).comp_hasDerivAt_of_eq (0 : ℝ)
        (Complex.ofRealCLM.hasDerivAt (x := 0)) (by simp)).congr_deriv (by simp)
    have hd2 := ((R 1).toContinuousLinearEquiv.hasFDerivAt
      (x := (P j (t, 0) : E4))).comp_hasDerivAt_of_eq (0 : ℝ)
      ((hΦ.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_const 0 t).prodMk hr) (by simp)) (by simp)
    have h := hd1.unique (hd2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => by
        simp only [comp_apply]
        exact hSp j t (u : ℂ)))
    rw [fderiv_comp _ (Kirby.Straightening.contDiff_toSphereThree.differentiable (by simp) _)
      ((S.contDiff_apply j).differentiable (by simp) _), S.core] at h
    simpa using h

/-- **A link with dots, its other components moved off the moving circles, is up to directions
the round circles of the dots beside the moved components.**  The components `f j` without dots
are moved by the tubes `P u`, that start with a parallel of the given tube; the circles of the
dots are `{w = γ u l}`; the rotation `R 1` puts the pole off the last position. -/
theorem exists_spatialModel_of_crossings {L : Knot.IntFramedLink (𝓡 3) S3 n}
    (T : Knot.Tube L.toLink) {d : Set (Fin n)} {c : Fin n → ℂ} {ε : ℝ}
    (hconf : Kirby.IsDotConfiguration (c '' d) ε)
    (hT : ∀ i ∈ d, T i '' (univ ×ˢ closedBall (0 : ℂ) 1) = {x : S3 | ‖secondCoord x - c i‖ ≤ ε})
    (h0 : ∀ i ∈ d, L.framing i = 0)
    (hlk : ∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (hf : range f = dᶜ) (ha : range a = d)
    (P : ∀ u, Knot.Tube (K u))
    (hP : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => P q.1 j q.2)
    (hcore : ∀ j t, P 0 j (t, 0) = L.toLink (f j) t) {z : Fin m → ℂ} (hz : ∀ j, z j ≠ 0)
    (hpar : ∀ j t, P 0 j (t, 1) = T (f j) (t, z j))
    (hγ : ∀ l, ContDiff ℝ ∞ fun u => γ u l) (hγ0 : ∀ l, γ 0 l = c (a l))
    (hγ1 : ∀ u l, ‖γ u l‖ < 1) (hγi : ∀ u, Injective (γ u))
    (hoff : ∀ u j t l, secondCoord (P u j (t, 0) : E4) ≠ γ u l)
    {R : ℝ → E4 ≃ₗᵢ[ℝ] E4} (hR0 : R 0 = LinearIsometryEquiv.refl ℝ E4)
    (hRs : ContDiff ℝ ∞ fun q : ℝ × E4 => R q.1 q.2)
    {δ : ℝ} (h : IsCircleSystem (R 1) (γ 1) δ)
    (hpole : ∀ j t, R 1 (P 1 j (t, 0)) ≠ SphereThree.northPole.1) :
    ∃ (G : SpatialFramedLink) (e : Fin m ≃ Fin G.numComponents)
      (hFG : (roundFramedLink h).IsApart G) (b : Fin n → Bool)
      (q : Fin n ≃ Fin ((roundFramedLink h).join G hFG).numComponents),
      (∀ j t, (toSphereThree (G.curve (e j) t) : E4) = R 1 (P 1 j (2 * π * t, 0))) ∧
      (∀ j t, fderiv ℝ (fun x => (toSphereThree x : E4)) (G.curve (e j) t)
          (G.framing (e j) t) =
        R 1 (fderiv ℝ (fun p => (P 1 j p : E4)) (2 * π * t, 0) (0, 1))) ∧
      SpatialModel ⟨L.toLink.reorient b, L.framing⟩ ((roundFramedLink h).join G hFG) q ∧
      ∀ i, i ∈ d ↔ (q i).val < (roundFramedLink h).numComponents := by
  have hfa : Bijective (Sum.elim f a) := by
    refine ⟨f.injective.sumElim a.injective fun j l e => ?_, fun i => ?_⟩
    · exact hf.subset (mem_range_self j) (e ▸ ha.subset (mem_range_self l))
    · by_cases hi : i ∈ d
      · obtain ⟨l, rfl⟩ := ha.superset hi; exact ⟨.inr l, rfl⟩
      · obtain ⟨j, rfl⟩ := hf.superset hi; exact ⟨.inl j, rfl⟩
  have hK : Knot.Link.IsSmoothFamily K := fun j =>
    ((hP j).comp (contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const))).congr
      fun p => ((P p.1).core j p.2).symm
  simp only [fun u j t => (P u).core j t] at hoff hpole
  -- the dotted components become round, the others move
  obtain ⟨Λ, hΛs, hΛf, hΛa⟩ := exists_family hfa hK hγ hγ1 hγi hoff
  obtain ⟨b, L', hL', hLd, hLn⟩ := exists_isotopicB_dotCircles T hconf hT c fun i _ => by
    rw [sub_self, norm_zero]; exact hconf.2.1.le
  have hLΛ : L' = Λ 0 := Knot.Link.ext fun i t => by
    obtain ⟨x, rfl⟩ := hfa.surjective i
    rcases x with j | l
    · rw [Sum.elim_inl, hΛf, (hLn _ (hf.subset (mem_range_self j))).2, ← hcore, (P 0).core]
    · refine Subtype.ext ?_
      rw [Sum.elim_inr, hΛa, hLd _ (ha.subset (mem_range_self l)), hγ0]
  have hiso : (L.toLink.reorient b).IsotopicB ((Λ 1).rotate (R 1)) :=
    ((hLΛ ▸ hL').trans (Knot.Link.isotopic_of_isSmoothFamily hΛs 0 1)).trans
      ((Λ 1).isotopic_rotate_of_path hR0 hRs)
  -- the moved components in space
  obtain ⟨Q, S, hQ, hSlk, hSd⟩ := exists_spatial_tube (P 1) hR0 hRs hpole
  have hτ := (S.hasTubeFramings_toPeriodOne_iff fun j =>
    ((P 1).corePair j).sphereLinkingNumber 0 1).2 hSlk
  let G : SpatialFramedLink :=
    ⟨Q.toPeriodOne, Canon.Link.normalField (L := Q.toPeriodOne) S.toPeriodOne 1,
      hτ.1.isFraming_normalField⟩
  have hGc : ∀ (j : Fin m) t, (toSphereThree (G.curve j t) : E4) =
      R 1 (P 1 j (2 * π * t, 0)) := fun j t => by
    show (toSphereThree (Q j (2 * π * t)) : E4) = _
    rw [Knot.toSphereThree_eq_stereoInv, (P 1).core, ← Knot.Link.coe_rotate_apply, ← hQ]
    rfl
  have hFc : ∀ (l : Fin k) t, (toSphereThree ((roundFramedLink h).curve l t) : E4) =
      R 1 (overDisc (unitPoint t, γ 1 l)) := fun l t => by
    refine (h.toSphereThree_roundTube l (t, 0)).trans ?_
    simp
  have hFG : (roundFramedLink h).IsApart G := fun (l : Fin k) (j : Fin m) s t e => by
    have h1 := congrArg (fun x => (toSphereThree x : E4)) e
    simp only [hFc, hGc, (P 1).core] at h1
    have h2 := congrArg secondCoord ((R 1).injective h1)
    rw [Kirby.secondCoord_overDisc] at h2
    exact hoff 1 j _ l h2.symm
  set q : Fin n ≃ Fin (k + m) :=
    (Equiv.ofBijective _ hfa).symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  have hqf : ∀ j, q (f j) = Fin.natAdd k j := fun j => by
    have e0 : (Equiv.ofBijective _ hfa).symm (f j) = .inl j := (Equiv.symm_apply_eq _).2 rfl
    simp [q, e0]
  have hqa : ∀ l, q (a l) = Fin.castAdd m l := fun l => by
    have e0 : (Equiv.ofBijective _ hfa).symm (a l) = .inr l := (Equiv.symm_apply_eq _).2 rfl
    simp [q, e0]
  refine ⟨G, Equiv.refl _, hFG, b, q, hGc, fun (j : Fin m) t => ?_, ⟨?_, fun i => ?_⟩, fun i => ?_⟩
  · show fderiv ℝ _ (Q j (2 * π * t)) (fderiv ℝ (S.toPeriodOne j) (t, 0) (0, 1)) = _
    rw [← hSd]
    congr 1
    have hd : HasFDerivAt (S.toPeriodOne j) _ (t, 0) :=
      ((S.contDiff_apply j).differentiable (by simp)
        (2 * π * t, 0)).hasFDerivAt.comp (t, (0 : ℂ)) (Knot.Tube.hasFDerivAt_mulFst (2 * π) (t, 0))
    rw [hd.fderiv]
    simp
  · refine hiso.trans (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => Subtype.ext ?_))
    show R 1 (Λ 1 i t : E4) = (Knot.stereoInv
      (((roundFramedLink h).join G hFG).curve (q i) ((2 * π)⁻¹ * t)) : E4)
    rw [← Knot.toSphereThree_eq_stereoInv]
    obtain ⟨x, rfl⟩ := hfa.surjective i
    rcases x with j | l
    · show R 1 (Λ 1 (f j) t : E4) =
        toSphereThree (((roundFramedLink h).join G hFG).curve (q (f j)) ((2 * π)⁻¹ * t))
      rw [hqf]
      erw [Canon.SpatialFramedLink.join_curve_right hFG j]
      rw [hGc, hΛf, (P 1).core, mul_inv_cancel_left₀ (by positivity)]
    · show R 1 (Λ 1 (a l) t : E4) =
        toSphereThree (((roundFramedLink h).join G hFG).curve (q (a l)) ((2 * π)⁻¹ * t))
      rw [hqa]
      erw [Canon.SpatialFramedLink.join_curve_left hFG l]
      rw [hFc, hΛa, unitPoint, mul_inv_cancel_left₀ (by positivity)]
  · obtain ⟨x, rfl⟩ := hfa.surjective i
    rcases x with j | l
    · show L.framing (f j) = ((roundFramedLink h).join G hFG).framingNumber (q (f j))
      rw [hqf]
      refine Eq.trans ?_ (Canon.SpatialFramedLink.framingNumber_join_right hFG j).symm
      refine Eq.trans ?_ (hτ.framingNumber_eq j).symm
      have hfam : Knot.Link.IsSmoothFamily fun u => (P u).corePair j := fun i =>
        (hP j).comp (contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const))
      have hi := (Knot.Link.isotopic_of_isSmoothFamily hfam 0 1).sphereLinkingNumber_eq 0 1
      rw [← hlk _ (hf.subset (mem_range_self j)),
        ← T.sphereLinkingNumber_curvePair_self (f j) (w := 0) (z := z j) (hz j).symm, ← hi]
      refine congrArg (fun M : Knot.Link (𝓡 3) S3 2 => M.sphereLinkingNumber 0 1)
        (Knot.Link.ext fun i t => ?_)
      fin_cases i
      · show T (f j) (t, 0) = P 0 j (t, ((0 : ℕ) : ℂ))
        rw [Nat.cast_zero, hcore, T.core]
      · show T (f j) (t, z j) = P 0 j (t, ((1 : ℕ) : ℂ))
        rw [Nat.cast_one, hpar]
    · show L.framing (a l) = ((roundFramedLink h).join G hFG).framingNumber (q (a l))
      rw [hqa]
      exact (h0 _ (ha.subset (mem_range_self l))).trans
        ((Canon.SpatialFramedLink.framingNumber_join_left hFG l).trans
          (framingNumber_roundFramedLink h l)).symm
  · obtain ⟨x, rfl⟩ := hfa.surjective i
    rcases x with j | l
    · have hn : (f j) ∉ d := hf.subset (mem_range_self j)
      show f j ∈ d ↔ (q (f j)).val < k
      simp [hn, hqf]
    · show a l ∈ d ↔ (q (a l)).val < k
      simp [ha.subset (mem_range_self l), hqa]

end HandleCalculus

end
