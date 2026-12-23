import Canon.Other.Proofs.Lemmas.Manifold.Surface.HandleSumTimesCircle
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.PunctureIsotopy
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SliceLink
import Canon.Other.Proofs.Lemmas.Skein.Slide.MovedCoreMeridian
import Canon.Other.Proofs.Lemmas.Skein.Threading.ColouredSupport
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.MeridianPairErasure
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.Splice
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.TorusValue
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.StraightCores

/-!
# A slice of a handle is a straight coloured strand

Let a surface of genus `g` less a point be embedded in a surface of genus `g + 1`, and let links
in their products with the circle agree on the image. In the bigger product a peripheral circle
threaded by the projection to a colour `j`, beside a non-separating curve of the handle threaded
by the projection to the colour `j / 2`, counts, up to a fixed non-zero factor, as the straight
circle over the point threaded by the colour `j` in the smaller product.

## Main results

* `Canon.exists_apply_slice_eq_straight`
-/

noncomputable section

open Set Polynomial
open scoped Manifold ContDiff Topology

namespace Canon

open QuantumRep (puncturedOpens)
open SkeinModule (threadEach)

section Colouring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R]

/-- A colouring by the point of each of two links gives one of their union. -/
private lemma eq_colour_union {L₁ L₂ : FramedLink I M} (h : Disjoint L₁.image L₂.image)
    {P₁ : Fin L₁.numComponents → R[X]} {P₂ : Fin L₂.numComponents → R[X]} {col : M → R[X]}
    (h₁ : ∀ i t, P₁ i = col (L₁.curve i t)) (h₂ : ∀ i t, P₂ i = col (L₂.curve i t))
    (i : Fin (L₁.numComponents + L₂.numComponents)) (t : ℝ) :
    Fin.append P₁ P₂ i = col ((L₁.union L₂ h).curve i t) := by
  show _ = col ((Fin.append L₁.band L₂.band i t).proj)
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left, Fin.append_left]; exact h₁ i t
  | right i => rw [Fin.append_right, Fin.append_right]; exact h₂ i t

/-- Links with the same framed points coloured by one function of the point have the same threaded
skein. -/
private lemma threadEach_eq_of_colouring [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    {o : ManifoldOrientation I M} {A : Rˣ}
    {K K' : FramedLink I M} {P : Fin K.numComponents → R[X]} {P' : Fin K'.numComponents → R[X]}
    (h : K.support = K'.support) (col : M → R[X]) (hP : ∀ i t, P i = col (K.curve i t))
    (hP' : ∀ i t, P' i = col (K'.curve i t)) :
    threadEach o A K P = threadEach o A K' P' :=
  SkeinModule.threadEach_eq_of_support_eq h P P' fun i j t e => by rw [hP i 0, hP' j t, e]

end Colouring

/-- The differential of a product map keeps the vectors along the circle. -/
private lemma tangentMap_comp_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {A : ClosedOrientedManifold 2} {N : ClosedOrientedManifold 3}
    (d : (A.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier) {f : M → A.carrier} {x : M}
    (hf : MDifferentiableAt I (𝓡 2) f x) (z : Circle) (w : EuclideanSpace ℝ (Fin 1)) :
    tangentMap (I.prod (𝓡 1)) (𝓡 3) (d ∘ Prod.map f (id : Circle → Circle))
        ⟨(x, z), ((0 : E), w)⟩ =
      tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d ⟨(f x, z), ((0 : EuclideanSpace ℝ (Fin 2)), w)⟩ := by
  rw [tangentMap_comp_at _ (d.contMDiff.mdifferentiableAt (by simp))
    (hf.prodMap mdifferentiableAt_id), SimpleClosedCurve.tangentMap_prodMap_id hf]
  refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext ?_ rfl)))
  exact (mfderiv I (𝓡 2) f x).map_zero

/-- A vertical vector is a multiple of the velocity of the circle. -/
private lemma exists_differential_circleExp_eq (θ : ℝ) {w : EuclideanSpace ℝ (Fin 1)}
    (hw : w ≠ 0) :
    ∃ η : ℝ, η ≠ 0 ∧ differential 𝓘(ℝ) (𝓡 1) Circle.exp θ η = w := by
  obtain ⟨η, hη⟩ := (TQFT.circleVelocityEquiv (Circle.exp θ)).surjective w
  refine ⟨η, fun h => ?_, by rw [TQFT.differential_circleExp]; exact hη⟩
  rw [h, map_zero] at hη
  exact hw hη.symm

/-- The formula of `exists_apply_slice_eq_straight` for the links over the outside of a
neighbourhood of the point, with a factor that may depend on the neighbourhood. -/
private theorem exists_apply_slice_eq_straight_of_nhds {r : ℕ} {a : ℂˣ} (hr : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (4 * r)) (g : ℕ) (G S : ClosedOrientedManifold 2)
    (NG NS : ClosedOrientedManifold 3) [ConnectedSpace NG.carrier] [ConnectedSpace NS.carrier]
    (hG : IsSurfaceOfType (g + 1) 0 G.carrier) (hS : IsSurfaceOfType g 0 S.carrier)
    (dG : (G.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ NG.carrier)
    (dS : (S.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ NS.carrier)
    (hdG : IsOrientationPreserving (G.orientation.prod TQFT.circleOrientation) NG.orientation dG)
    (hdS : IsOrientationPreserving (S.orientation.prod TQFT.circleOrientation) NS.orientation dS)
    (x₀ : S.carrier) (e : puncturedOpens ({x₀} : Finset S.carrier) → G.carrier)
    (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e) (hei : Function.Injective e)
    (heo : IsOrientationPreserving (S.orientation.restrict (puncturedOpens {x₀})) G.orientation e)
    (c : SimpleClosedCurve (𝓡 2) (puncturedOpens ({x₀} : Finset S.carrier)))
    (hc : c.IsPeripheralAt x₀) (l : SimpleClosedCurve (𝓡 2) G.carrier)
    (hl : Disjoint l.range (range e)) (hln : IsConnected (l.range)ᶜ)
    (ΦG : SkeinModule NG.orientation ℂ a →ₗ[ℂ] ℂ) (ΦS : SkeinModule NS.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦG : ∀ (K : FramedLink (𝓡 3) NG.carrier) v,
      NG.IsPairValue (2 * r) a K v → v = ΦG (SkeinModule.mk NG.orientation ℂ a K))
    (hΦS : ∀ (K : FramedLink (𝓡 3) NS.carrier) v,
      NS.IsPairValue (2 * r) a K v → v = ΦS (SkeinModule.mk NS.orientation ℂ a K))
    (τc τl : Circle) {wc wl : EuclideanSpace ℝ (Fin 1)} (hwc : wc ≠ 0) (hwl : wl ≠ 0)
    {O : Set S.carrier} (hO : O ∈ 𝓝 x₀) :
    ∃ Λ : ℂ, Λ ≠ 0 ∧ ∀ (j : ℕ), Even j → j ≤ r - 2 → ∀ π q : ℂ[X],
      (∀ i : ℕ, i ≤ r - 2 → π.eval (GenusOneSpace.meridianEigenvalue a i) =
        if i = j then 1 else 0) →
      (∀ i : ℕ, i ≤ r - 2 → q.eval (GenusOneSpace.meridianEigenvalue a i) =
        if i = j / 2 then 1 else 0) →
      ∀ L : FramedLink ((𝓡 2).prod (𝓡 1)) (puncturedOpens ({x₀} : Finset S.carrier) × Circle),
      (∀ p ∈ L.image, p.2 ≠ τc) → (∀ p ∈ L.image, (p.1 : S.carrier) ∉ O) →
      ∀ (LG CG : FramedLink (𝓡 3) NG.carrier) (hGd : Disjoint LG.image CG.image)
        (LS CS : FramedLink (𝓡 3) NS.carrier) (hSd : Disjoint LS.image CS.image),
      LG.support = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) (dG ∘ Prod.map e id) '' L.support →
      LS.support = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) (dS ∘ Prod.map Subtype.val id) '' L.support →
      ∀ hCG : CG.numComponents = 2,
      (∀ t, CG.band (Fin.cast hCG.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
        ⟨(e (c t), τc), ((0 : EuclideanSpace ℝ (Fin 2)), wc)⟩) →
      (∀ t, CG.band (Fin.cast hCG.symm 1) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
        ⟨(l t, τl), ((0 : EuclideanSpace ℝ (Fin 2)), wl)⟩) →
      ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ∀ hCS : CS.numComponents = 1,
      (∀ t, CS.band (Fin.cast hCS.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dS
        ⟨(x₀, Circle.exp (2 * Real.pi * t)), (v, (0 : EuclideanSpace ℝ (Fin 1)))⟩) →
      ΦG (threadEach NG.orientation a (LG.union CG hGd)
          (Fin.append (fun _ => X) fun i => if (i : ℕ) = 0 then π else q)) =
        Λ * ΦS (threadEach NS.orientation a (LS.union CS hSd)
          (Fin.append (fun _ => X) fun _ => Chebyshev.S ℂ (j : ℤ))) := by
  classical
  have : ConnectedSpace S.carrier := hS.connectedSpace
  obtain ⟨T, NT, _, dT, pT, p, fT, ψ, D, hdT, hpT, hpTi, hp, hpO, hD₁, hD₂, hfT, hm₁, hm₂,
      hcurve⟩ :=
    exists_tubeSplice_handleSum G S NG NS hG hS dG dS hdG hdS x₀ e he hei heo l hl hln hO
  let P := puncturedOpens ({x₀} : Finset S.carrier)
  have hP : ∀ y, y ∈ P ↔ y ≠ x₀ := fun y => by simp [P, puncturedOpens]
  -- the small circle round the point
  have hPC : Skein.IsPunctureChart (𝓡 2) P p x₀ := ⟨hp, Subset.antisymm
    (fun y hy => not_not.1 fun h => hy.2 ((hP y).2 h))
    (singleton_subset_iff.2 ⟨⟨0, hp.apply_zero⟩, fun h => (hP x₀).1 h rfl⟩)⟩
  let δ := hPC.loop (show (0 : ℝ) < 3 by norm_num)
  obtain ⟨Φ, hΦ, hΦ₀, hΦ₁⟩ := hc.isIsotopic_loop hPC (show (0 : ℝ) < 3 by norm_num)
  -- the longitude of the torus of the handle
  have hψd : ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) ψ.symm x) := fun x =>
    ((ψ.symm.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  let la : SimpleClosedCurve (𝓡 2) T.carrier :=
    (Skein.Torus.curve (1, 1) 1 0 isCoprime_one_left).map ψ.symm.contMDiff ψ.symm.injective hψd
  have hla : ∀ t, la t = ψ.symm (Circle.exp (2 * Real.pi * t), 1) := fun t => by
    show ψ.symm (Skein.Torus.line (1, 1) 1 0 t) = _
    simp [Skein.Torus.line]
  have hla' : ∀ t, la t ∉ range pT ∧ fT (la t) = l t := fun t => by
    obtain ⟨b, hb, hbl, hbψ⟩ := hcurve t
    rw [hla, ← hbψ, ψ.symm_apply_apply]
    exact ⟨hb, hbl⟩
  have hx : (ψ (pT 0)).2 ≠ 1 := fun h => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective (ψ (pT 0)).1
    obtain ⟨b, hb, -, hbψ⟩ := hcurve (s / (2 * Real.pi))
    refine hb ⟨0, ψ.injective ?_⟩
    show ψ (pT 0) = ψ b
    rw [hbψ, mul_div_cancel₀ _ (by positivity), hs]
    exact Prod.ext rfl h
  -- the framings of the cores
  set vT := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) pT 0 (1 : ℂ) with hvT
  have hvT0 : vT ≠ 0 := fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
    (((hpT 0).mfderivToContinuousLinearEquiv (by simp)).injective (h.trans (map_zero _).symm))
  have hp' : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by
    rwa [← mul_assoc]
  obtain ⟨ΦT, hΦT, -⟩ := NT.exists_pairFunctional (p := 2 * r) (by omega) hp'
  obtain ⟨cT, hcT, hTT⟩ :=
    SectorTrace.exists_apply_torusHandle_eq (by omega) ha T ψ NT dT ΦT hΦT
  replace hTT := hTT (pT 0) hx τl vT hvT0 wl hwl
  obtain ⟨C₁, e₁, hb₁, hi₁⟩ := D.isFramedLinkTubes₁.exists_straightCores
  obtain ⟨C₂, e₂, hb₂, hi₂⟩ := D.isFramedLinkTubes₂.exists_straightCores
  have hC₁ : C₁.numComponents = 1 := (Fin.equiv_iff_eq.1 ⟨e₁⟩).symm
  have hC₂ : C₂.numComponents = 1 := (Fin.equiv_iff_eq.1 ⟨e₂⟩).symm
  have hB₁ : ∀ i t, C₁.band i t =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (D.tube₁ ∘ Link.tubeCover) ⟨(t, 0), ((0 : ℝ), 1)⟩ :=
    fun i t => by
      obtain ⟨k, rfl⟩ := e₁.surjective i
      exact hb₁ k t
  have hB₂ : ∀ i t, C₂.band i t =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (D.tube₂ ∘ Link.tubeCover) ⟨(t, 0), ((0 : ℝ), 1)⟩ :=
    fun i t => by
      obtain ⟨k, rfl⟩ := e₂.surjective i
      exact hb₂ k t
  obtain ⟨C, hC, hF⟩ := D.exists_apply_eq_sum hr ha ΦT ΦS ΦG hΦT hΦS hΦG C₁ hC₁ (hB₁ _) C₂ hC₂
    (hB₂ _)
  refine ⟨C * cT, mul_ne_zero hC hcT, fun j hje hj π q hπ hq L hLτ hLO LG CG hGd LS CS hSd hLG hLS
    hCG hCG₀ hCG₁ v hv hCS hCS₀ => ?_⟩
  -- the maps of the punctured surface times the circle
  let fG : P × Circle → NG.carrier := dG ∘ Prod.map e (id : Circle → Circle)
  let fS : P × Circle → NS.carrier :=
    dS ∘ Prod.map (Subtype.val : P → S.carrier) (id : Circle → Circle)
  have hvo := S.orientation.isOrientationPreserving_restrict P
  have hprod : ∀ {A : ClosedOrientedManifold 2} {M : ClosedOrientedManifold 3}
      {d : (A.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ M.carrier} {f : P → A.carrier},
      IsOrientationPreserving (A.orientation.prod TQFT.circleOrientation) M.orientation d →
      ContMDiff (𝓡 2) (𝓡 2) ∞ f →
      IsOrientationPreserving (S.orientation.restrict P) A.orientation f →
      ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (d ∘ Prod.map f (id : Circle → Circle)) ∧
        IsOrientationPreserving ((S.orientation.restrict P).prod TQFT.circleOrientation)
          M.orientation (d ∘ Prod.map f (id : Circle → Circle)) :=
    fun {A M d f} hd hf hfo => ⟨d.contMDiff.comp (hf.prodMap contMDiff_id),
      hd.comp (hfo.prodMap (isOrientationPreserving_id _) (hf.mdifferentiable (by simp))
        mdifferentiable_id) (d.contMDiff.mdifferentiable (by simp))
        ((hf.prodMap contMDiff_id).mdifferentiable (by simp))⟩
  obtain ⟨hfG, hfGo⟩ : ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ fG ∧ _ := hprod hdG he heo
  obtain ⟨hfS, hfSo⟩ : ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ fS ∧ _ :=
    hprod hdS contMDiff_subtype_val hvo
  have hfGi : Function.Injective fG := dG.injective.comp (hei.prodMap Function.injective_id)
  have hfSi : Function.Injective fS :=
    dS.injective.comp (Subtype.val_injective.prodMap Function.injective_id)
  have hdGd : ∀ x, Function.Injective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG x) := fun x =>
    ((dG.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  have hdTd : ∀ x, Function.Injective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) dT x) := fun x =>
    ((dT.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  -- the longitude and the links over the punctured surface with a circle at the time `τc`
  let lG := (l.sliceLink τl hwl).map dG.contMDiff dG.injective hdGd
  let Kγ : ∀ γ : SimpleClosedCurve (𝓡 2) P, FramedLink ((𝓡 2).prod (𝓡 1)) (P × Circle) := fun γ =>
    L.union (γ.sliceLink τc hwc) (disjoint_left.2 fun x hx hx' => by
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx'
      exact hLτ _ hx rfl)
  have hdlG : ∀ γ, Disjoint lG.image
      ((Kγ γ).map hfG hfGi hfGo.injective_mfderiv).image := fun γ => by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    rw [FramedLink.image_map] at hx'
    obtain ⟨y, -, hy⟩ := hx'
    exact hl.notMem_of_mem_left ⟨t, rfl⟩ ⟨y.1, congrArg Prod.fst (dG.injective hy) ⟩
  let KG : ∀ γ : SimpleClosedCurve (𝓡 2) P, FramedLink (𝓡 3) NG.carrier := fun γ =>
    lG.union ((Kγ γ).map hfG hfGi hfGo.injective_mfderiv) (hdlG γ)
  let QS : Fin (L.numComponents + 1) → ℂ[X] := Fin.append (fun _ => X) fun _ => π
  let QG : Fin (1 + (L.numComponents + 1)) → ℂ[X] := Fin.append (fun _ => q) QS
  -- colours by the point
  let colG : NG.carrier → ℂ[X] := fun x =>
    if (dG.symm x).1 ∈ range e then if (dG.symm x).2 = τc then π else X else q
  have hcolGl : ∀ t, colG (dG (l t, τl)) = q := fun t => by
    simp only [colG, Diffeomorph.symm_apply_apply]
    rw [if_neg (hl.notMem_of_mem_left ⟨t, rfl⟩)]
  have hcolGc : ∀ y : P, colG (fG (y, τc)) = π := fun y => by
    simp only [colG, fG, Function.comp_apply, Diffeomorph.symm_apply_apply, Prod.map_apply, id_eq]
    simp
  have hcolGL : ∀ y ∈ L.image, colG (fG y) = X := fun y hy => by
    simp only [colG, fG, Function.comp_apply, Diffeomorph.symm_apply_apply, Prod.map_fst,
      Prod.map_snd, id_eq]
    rw [if_pos (mem_range_self y.1), if_neg (hLτ y hy)]
  have hcolKγ : ∀ γ i t, QS i = colG (fG ((Kγ γ).curve i t)) := fun γ i t =>
    eq_colour_union (L₁ := L) (L₂ := γ.sliceLink τc hwc) (P₁ := fun _ => X) (P₂ := fun _ => π)
      (col := colG ∘ fG) _ (fun i t => (hcolGL _ (L.proj_band_mem_image i t)).symm)
      (fun i t => (hcolGc (γ t)).symm) i t
  have hcolK : ∀ γ i t, QG i = colG ((KG γ).curve i t) := fun γ i t =>
    eq_colour_union (L₁ := lG) (L₂ := (Kγ γ).map hfG hfGi hfGo.injective_mfderiv)
      (P₁ := fun _ => q) (P₂ := QS) (col := colG) _ (fun i t => (hcolGl t).symm) (hcolKγ γ) i t
  let slice : Set P → Set (TangentBundle ((𝓡 2).prod (𝓡 1)) (P × Circle)) := fun s =>
    (fun y => (⟨(y, τc), ((0 : EuclideanSpace ℝ (Fin 2)), wc)⟩ :
      TangentBundle ((𝓡 2).prod (𝓡 1)) (P × Circle))) '' s
  have hsuppγ : ∀ γ, (Kγ γ).support = L.support ∪ slice γ.range := fun γ =>
    (FramedLink.support_union _ _ _).trans
      (congrArg _ (SimpleClosedCurve.support_sliceLink γ τc hwc))
  have hsuppK : ∀ γ, (KG γ).support = lG.support ∪
      tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) fG '' (L.support ∪ slice γ.range) := fun γ =>
    (FramedLink.support_union _ _ _).trans (congrArg _
      ((FramedLink.support_map _ _ _ _).trans (congrArg _ (hsuppγ γ))))
  -- the links beside the circle `c` and beside the small circle
  have hstart : threadEach NG.orientation a (LG.union CG hGd)
      (Fin.append (fun _ => X) fun i => if (i : ℕ) = 0 then π else q) =
      threadEach NG.orientation a (KG δ) QG := by
    have hlG : lG.support = range fun t => tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
        ⟨(l t, τl), ((0 : EuclideanSpace ℝ (Fin 2)), wl)⟩ := by
      refine (FramedLink.support_map _ _ _ _).trans ?_
      rw [SimpleClosedCurve.support_sliceLink, SimpleClosedCurve.range, ← range_comp, ← range_comp]
      rfl
    have hfc : ∀ t, tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) fG
        ⟨(c t, τc), ((0 : EuclideanSpace ℝ (Fin 2)), wc)⟩ =
        tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
          ⟨(e (c t), τc), ((0 : EuclideanSpace ℝ (Fin 2)), wc)⟩ := fun t =>
      tangentMap_comp_slice dG (he.mdifferentiableAt (by simp)) τc wc
    have hcases : ∀ i : Fin CG.numComponents,
        i = Fin.cast hCG.symm 0 ∨ i = Fin.cast hCG.symm 1 := fun i => by
      rcases (Fin.forall_fin_two (p := fun k => k = 0 ∨ k = 1)).2 ⟨.inl rfl, .inr rfl⟩
        (Fin.cast hCG i) with h | h
      exacts [.inl (Fin.ext (congrArg Fin.val h :)), .inr (Fin.ext (congrArg Fin.val h :))]
    have hCGs : CG.support = range (fun t => tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
        ⟨(e (c t), τc), ((0 : EuclideanSpace ℝ (Fin 2)), wc)⟩) ∪ lG.support := by
      rw [hlG, show (fun t => tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
        ⟨(e (c t), τc), ((0 : EuclideanSpace ℝ (Fin 2)), wc)⟩) =
          CG.band (Fin.cast hCG.symm 0) from funext fun t => (hCG₀ t).symm,
        show (fun t => tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
        ⟨(l t, τl), ((0 : EuclideanSpace ℝ (Fin 2)), wl)⟩) =
          CG.band (Fin.cast hCG.symm 1) from funext fun t => (hCG₁ t).symm]
      refine Subset.antisymm (iUnion_subset fun i => ?_)
        (union_subset (subset_iUnion_of_subset _ Subset.rfl)
          (subset_iUnion_of_subset _ Subset.rfl))
      rcases hcases i with rfl | rfl
      exacts [subset_union_left, subset_union_right]
    have h₁ : threadEach NG.orientation a (LG.union CG hGd)
        (Fin.append (fun _ => X) fun i => if (i : ℕ) = 0 then π else q) =
        threadEach NG.orientation a (KG c) QG := by
      refine threadEach_eq_of_colouring ?_ colG ?_ (hcolK c)
      · rw [FramedLink.support_union, hLG, hCGs, hsuppK, image_union, ← union_assoc,
          union_comm _ lG.support]
        refine congrArg₂ _ rfl (congrArg₂ _ rfl ?_)
        simp only [slice, SimpleClosedCurve.range, ← range_comp]
        exact congrArg range (funext fun t => (hfc t).symm)
      · refine eq_colour_union hGd (fun i t => ?_) fun i t => ?_
        · obtain ⟨y, hy, hyi⟩ : LG.band i t ∈
              tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) fG '' L.support :=
            hLG ▸ mem_iUnion.2 ⟨i, t, rfl⟩
          show X = colG (LG.band i t).proj
          rw [← hyi]
          exact (hcolGL _ (mem_image_of_mem _ hy)).symm
        · show _ = colG (CG.band i t).proj
          rcases hcases i with rfl | rfl
          · rw [hCG₀]
            exact (hcolGc (c t)).symm
          · rw [hCG₁]
            exact (hcolGl t).symm
    have hfam : FramedLink.IsSmoothFamily (I := 𝓡 3) (M := NG.carrier)
        fun (i : Fin (1 + (L.numComponents + 1))) (x : ℝ × ℝ) => (KG (Φ x.1)).band i x.2 := by
      refine ⟨fun i => ?_, fun s => (KG (Φ s)).isFramedLinkBand⟩
      induction i using Fin.addCases with
      | left i =>
        exact ((lG.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff).congr
          fun x => congrFun (Fin.append_left _ _ i) x.2
      | right i =>
        have hin : ∀ i : Fin (L.numComponents + 1), ContMDiff 𝓘(ℝ, ℝ × ℝ)
            ((𝓡 2).prod (𝓡 1)).tangent ∞ fun x : ℝ × ℝ => (Kγ (Φ x.1)).band i x.2 := fun i => by
          induction i using Fin.addCases with
          | left i =>
            exact ((L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff).congr
              fun x => congrFun (Fin.append_left _ _ i) x.2
          | right i =>
            exact ((SimpleClosedCurve.isSmoothFamily_slice hΦ τc hwc).1 0).congr
              fun x => congrFun (Fin.append_right _ _ i) x.2
        exact ((hfG.contMDiff_tangentMap (by simp)).comp (hin i)).congr
          fun x => congrFun (Fin.append_right _ _ i) x.2
    have hrange : ∀ γ γ', γ.range = γ'.range →
        threadEach NG.orientation a (KG γ) QG = threadEach NG.orientation a (KG γ') QG :=
      fun γ γ' h => threadEach_eq_of_colouring (by rw [hsuppK, hsuppK, h]) colG (hcolK γ)
        (hcolK γ')
    rw [h₁, hrange c (Φ 0) (congrArg range hΦ₀).symm, ← hrange (Φ 1) δ hΦ₁]
    exact hfam.threadEach_eq QG 0 1
  -- the pieces in the two products
  have hcore₁ : ∀ b z, b ≠ pT 0 → dT (b, z) ∉ coreCircle D.tube₁ := fun b z h => by
    rw [hD₁, mem_coreCircle_straightTube]
    simpa using h
  have hcore₂ : ∀ y : P × Circle, fS y ∉ coreCircle D.tube₂ := fun y => by
    rw [hD₂, mem_coreCircle_straightTube]
    simpa [fS, hp.apply_zero] using (hP _).1 y.1.2
  let K₁ := (la.sliceLink τl hwl).map dT.contMDiff dT.injective hdTd
  let K₂ := (Kγ δ).map hfS hfSi hfSo.injective_mfderiv
  have hmem₁ : ∀ {x}, x ∈ K₁.image → ∃ t, x = dT (la t, τl) := fun hx => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact ⟨t, rfl⟩
  have hmem₂ : ∀ {x}, x ∈ K₂.image → ∃ y : P × Circle, x = fS y ∧
      ((y.1 : S.carrier) ∉ O ∨ ∃ t : ℝ, (y.1 : S.carrier) = p ((3 : ℝ) •
        SimpleClosedCurve.unitCircle t)) := fun hx => by
    rw [FramedLink.image_map, FramedLink.image_union] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, rfl, ?_⟩
    rcases hy with hy | hy
    · exact .inl (hLO y hy)
    · obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hy
      exact .inr ⟨t, rfl⟩
  have hoff₁ : Disjoint K₁.image (D.tube₁ '' {q | ‖q.2‖ ≤ 2}) := disjoint_left.2 fun x hx hx' => by
    obtain ⟨t, rfl⟩ := hmem₁ hx
    obtain ⟨y, -, hy⟩ := hx'
    rw [hD₁] at hy
    exact (hla' t).1 ⟨y.2, congrArg Prod.fst (dT.injective hy) ⟩
  have hoff₂ : Disjoint K₂.image (D.tube₂ '' {q | ‖q.2‖ ≤ 2}) := disjoint_left.2 fun x hx hx' => by
    obtain ⟨y, rfl, hy⟩ := hmem₂ hx
    obtain ⟨z, hz, hzy⟩ := hx'
    rw [hD₂] at hzy
    have hzy' : p z.2 = y.1 := congrArg Prod.fst (dS.injective hzy)
    rcases hy with hy | ⟨t, hy⟩
    · exact hy (hzy' ▸ hpO (mem_range_self _))
    · have hz' : ‖z.2‖ ≤ 2 := hz
      rw [hp.isOpenEmbedding.injective (hzy'.trans hy), norm_smul,
        Skein.norm_unitCircle] at hz'
      norm_num at hz'
  have hd₁ : Disjoint K₁.image C₁.image := by
    refine hoff₁.mono_right ?_
    rw [hi₁, iUnion_const]
    rintro _ ⟨z, rfl⟩
    exact ⟨(z, 0), by simp, rfl⟩
  have hd₂ : Disjoint K₂.image C₂.image := by
    refine hoff₂.mono_right ?_
    rw [hi₂, iUnion_const]
    rintro _ ⟨z, rfl⟩
    exact ⟨(z, 0), by simp, rfl⟩
  have hbl : ∀ i t, (KG δ).band (Equiv.refl _ (Fin.castAdd (Kγ δ).numComponents i)) t =
      tangentMap (𝓡 3) (𝓡 3) D.map₁ (K₁.band i t) := fun i t => by
    refine (congrFun (Fin.append_left lG.band _ i) t).trans ?_
    show tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG ⟨(l t, τl), ((0 : EuclideanSpace ℝ (Fin 2)), wl)⟩ =
      tangentMap (𝓡 3) (𝓡 3) D.map₁ (tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dT
        ⟨(la t, τl), ((0 : EuclideanSpace ℝ (Fin 2)), wl)⟩)
    have hne : la t ≠ pT 0 := fun h => (hla' t).1 ⟨0, h.symm⟩
    rw [← tangentMap_comp_at _ ((D.isLocalDiffeomorphAt₁ _
        (hcore₁ _ τl hne)).mdifferentiableAt (by simp))
      (dT.contMDiff.mdifferentiableAt (by simp)),
      show D.map₁ ∘ dT = dG ∘ Prod.map fT (id : Circle → Circle) from funext fun y => hm₁ y.1 y.2,
      tangentMap_comp_slice dG (hfT _ hne), (hla' t).2]
  have hbr : ∀ i t, (KG δ).band (Equiv.refl _ (Fin.natAdd 1 i)) t =
      tangentMap (𝓡 3) (𝓡 3) D.map₂ (K₂.band i t) := fun i t => by
    refine (congrFun (Fin.append_right lG.band _ i) t).trans ?_
    show tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) fG ((Kγ δ).band i t) =
      tangentMap (𝓡 3) (𝓡 3) D.map₂ (tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) fS ((Kγ δ).band i t))
    rw [← tangentMap_comp_at _ ((D.isLocalDiffeomorphAt₂ _ (hcore₂ _)).mdifferentiableAt (by simp))
      (hfS.mdifferentiableAt (by simp)),
      show D.map₂ ∘ fS = fG from funext fun y => hm₂ y.1 y.2]
  have hsum := hF K₁ K₂ hoff₁ hoff₂ hd₁ hd₂ (KG δ) (Equiv.refl _) hbl hbr (fun _ => q) QS
  -- the side of the handle
  have htorus : ΦT (threadEach NT.orientation a (K₁.union C₁ hd₁)
      (Fin.append (fun _ => q) fun _ => Chebyshev.S ℂ (j : ℤ))) = cT := by
    have hj2 : 2 * (j / 2) = j := Nat.two_mul_div_two_of_even hje
    have h2 : (K₁.union C₁ hd₁).numComponents = 2 := by
      show 1 + C₁.numComponents = 2
      omega
    refine Eq.trans (congrArg ΦT (congrArg (threadEach NT.orientation a _) ?_))
      (hTT (j / 2) (by omega) q hq (K₁.union C₁ hd₁) h2 (fun t => ?_) fun t => ?_)
    · funext (i : Fin (K₁.numComponents + C₁.numComponents))
      induction i using Fin.addCases with
      | left i =>
        exact (Fin.append_left _ _ i).trans (if_pos (Nat.lt_one_iff.1
          (show (i : ℕ) < 1 from i.isLt))).symm
      | right i =>
        refine (Fin.append_right _ _ i).trans ?_
        exact ((if_neg (show ((Fin.natAdd K₁.numComponents i : Fin _) : ℕ) ≠ 0 from
          Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _)))).trans
            (by rw [hj2])).symm
    · refine (congrFun (Fin.append_left K₁.band C₁.band (0 : Fin 1)) t).trans ?_
      show tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dT
        ⟨(la t, τl), ((0 : EuclideanSpace ℝ (Fin 2)), wl)⟩ = _
      rw [hla]
    · refine (congrFun (Fin.append_right K₁.band C₁.band (Fin.cast hC₁.symm 0)) t).trans
        ((hB₁ _ t).trans ?_)
      rw [hD₁]
      exact tangentMap_straightTube_tubeCover dT hpT.contMDiff t 1
  -- the side of the surface
  let τ := straightTube dS p
  have hτ' : IsOrientedTube NS.orientation (coreCircle τ) τ := by
    have := D.isFramedLinkTubes₂.tube 0
    rwa [hD₂] at this
  have hτo := SolidTorus.isOrientationPreserving_of_isOrientedTube hτ'
  let LS' := L.map hfS hfSi hfSo.injective_mfderiv
  have hLS' : Disjoint LS'.image (range τ) := disjoint_left.2 fun x hx hx' => by
    rw [FramedLink.image_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨z, hz⟩ := hx'
    have h1 : p z.2 = y.1 := congrArg Prod.fst (dS.injective hz)
    exact hLO y hy (h1 ▸ hpO (mem_range_self _))
  obtain ⟨Ψ, -, hΨ⟩ := SkeinModule.exists_linearMap_threadEach_tube_union (A := a)
    hτ'.isLocalDiffeomorph.contMDiff hτ'.isOpenEmbedding.injective hτo LS' hLS'
    (fun _ => (X : ℂ[X]))
  have hdis : ∀ C : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ), Disjoint
      (C.map hτ'.isLocalDiffeomorph.contMDiff hτ'.isOpenEmbedding.injective
        hτo.injective_mfderiv).image LS'.image := fun C => by
    rw [FramedLink.image_map]
    exact (hLS'.mono_right (image_subset_range _ _)).symm
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective τc
  obtain ⟨η, hη, hηw⟩ := exists_differential_circleExp_eq θ hwc
  obtain ⟨u, hu⟩ : ∃ u : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p 0 u = v :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential 𝓘(ℝ, ℂ) (𝓡 2) p 0).toLinearMap)
      (Complex.finrank_real_complex.trans finrank_euclideanSpace_fin.symm)).1
      (hp.injective_mfderiv 0) v
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hv (hu.symm.trans (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p 0).map_zero)
  have hpc := hp.contMDiff
  have hturn : ∀ t, SolidTorus.turn 1 t = SimpleClosedCurve.unitCircle t := fun t => by
    show Complex.exp _ = Complex.exp _
    congr 1
    push_cast
    ring
  have hline : ∀ t, τ (SolidTorus.cover (SolidTorus.windingCurve 1 0 0 t)) =
      dS (x₀, Circle.exp (2 * Real.pi * t)) := fun t => by
    simp [τ, straightTube, SolidTorus.cover, SolidTorus.windingCurve, hp.apply_zero]
  have hcoreB : ∀ (w : ℂ) t, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ
      (SolidTorus.coverPoint (SolidTorus.windingCurve 1 0 0 t)
        (SolidTorus.windingFraming 0 0 w t)) =
      tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dS ⟨(x₀, Circle.exp (2 * Real.pi * t)),
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p 0 w, (0 : EuclideanSpace ℝ (Fin 1)))⟩ := fun w t => by
    rw [show τ = straightTube dS p from rfl, tangentMap_straightTube_coverPoint dS hpc]
    refine congrArg _ (Bundle.TotalSpace.ext ?_ (heq_of_eq (Prod.ext ?_ ?_)))
    · simp [SolidTorus.windingCurve, hp.apply_zero]
    · have key : ∀ {z z' : ℂ}, z = 0 → z' = w → (differential 𝓘(ℝ, ℂ) (𝓡 2) p z z') =
          differential 𝓘(ℝ, ℂ) (𝓡 2) p 0 w := by
        rintro _ _ rfl rfl
        rfl
      exact key (by simp [SolidTorus.windingCurve])
        (by simp [SolidTorus.windingFraming, SolidTorus.turn])
    · simp [SolidTorus.windingFraming]
  have hterm : ∀ n : ℕ, ΦS (threadEach NS.orientation a (K₂.union C₂ hd₂)
      (Fin.append QS fun _ => Chebyshev.S ℂ (n : ℤ))) =
      π.eval (GenusOneSpace.meridianEigenvalue a n) *
        ΦS (threadEach NS.orientation a (LS.union CS hSd)
          (Fin.append (fun _ => X) fun _ => Chebyshev.S ℂ (n : ℤ))) := by
    intro n
    let S₀ : ℂ[X] := Chebyshev.S ℂ (n : ℤ)
    let colS : NS.carrier → ℂ[X] := fun x =>
      if (dS.symm x).1 = x₀ then S₀ else if (dS.symm x).2 = τc then π else X
    have hS₀ : ∀ z, colS (dS (x₀, z)) = S₀ := fun z => by simp [colS]
    have hSc : ∀ y : P, colS (fS (y, τc)) = π := fun y => by
      simp [colS, fS, (hP _).1 y.2]
    have hSL : ∀ y ∈ L.image, colS (fS y) = X := fun y hy => by
      simp [colS, fS, (hP _).1 y.1.2, hLτ y hy]
    have hLS'band : ∀ i t, colS ((LS'.band i t).proj) = X := fun i t =>
      hSL _ (L.proj_band_mem_image i t)
    let M₂ := SolidTorus.coverLink (SolidTorus.isCoverLink_movedCoreMeridian (θ := θ) (w := 0)
      (show (0 : ℝ) < 3 by norm_num) (one_ne_zero (α := ℂ)) (.inl hη))
    let C₀ := SolidTorus.coverLink (SolidTorus.isCoverLink_parallel 0
      (r := fun _ : Fin 1 => (0 : ℝ)) (fun _ _ _ => Subsingleton.elim _ _) (w := fun _ => u)
      fun _ => hu0)
    have hmer : ∀ t, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ (M₂.band (1 : Fin 2) t) =
        tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) fS
          ⟨(δ t, τc), ((0 : EuclideanSpace ℝ (Fin 2)), wc)⟩ := fun t => by
      show tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ
        (SolidTorus.coverPoint (((θ, (0 : ℂ)) : ℝ × ℂ) + SolidTorus.windingCurve 0 1 3 t)
          (SolidTorus.windingFraming 1 η ((0 : ℝ) : ℂ) t)) = _
      rw [show τ = straightTube dS p from rfl, tangentMap_straightTube_coverPoint dS hpc,
        show fS = dS ∘ Prod.map (Subtype.val : P → S.carrier) (id : Circle → Circle) from rfl,
        tangentMap_comp_slice dS
          ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))]
      refine congrArg _ (Bundle.TotalSpace.ext ?_ (heq_of_eq (Prod.ext ?_ ?_)))
      · simp [SolidTorus.windingCurve, hθ, δ, Skein.IsPunctureChart.loop_apply, hturn,
          Complex.real_smul]
      · simp [SolidTorus.windingFraming]
        exact (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p _).map_zero
      · simp [SolidTorus.windingCurve, SolidTorus.windingFraming, hηw]
    have hM₀ : ∀ t, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ (M₂.band (0 : Fin 2) t) =
        C₂.band (Fin.cast hC₂.symm 0) t := fun t => by
      rw [hB₂, hD₂, tangentMap_straightTube_tubeCover dS hpc, hp.apply_zero]
      exact hcoreB 1 t
    have h₁ : threadEach NS.orientation a (K₂.union C₂ hd₂) (Fin.append QS fun _ => S₀) =
        threadEach NS.orientation a
          ((M₂.map hτ'.isLocalDiffeomorph.contMDiff hτ'.isOpenEmbedding.injective
            hτo.injective_mfderiv).union LS' (hdis M₂)) (Fin.append ![S₀, π] fun _ => X) := by
      refine threadEach_eq_of_colouring ?_ colS ?_ ?_
      · have hc2 : C₂.support = range fun t =>
            tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ (M₂.band (0 : Fin 2) t) := by
          rw [show (fun t => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ
            (M₂.band (0 : Fin 2) t)) = C₂.band (Fin.cast hC₂.symm 0) from funext hM₀]
          refine Subset.antisymm (iUnion_subset fun i => ?_)
            (subset_iUnion_of_subset _ Subset.rfl)
          rw [show i = Fin.cast hC₂.symm 0 from Fin.ext (by have := i.isLt; simp; omega)]
        have hm2 : (M₂.map hτ'.isLocalDiffeomorph.contMDiff hτ'.isOpenEmbedding.injective
            hτo.injective_mfderiv).support =
            (range fun t => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ (M₂.band (0 : Fin 2) t)) ∪
              range fun t => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ (M₂.band (1 : Fin 2) t) :=
          Subset.antisymm (iUnion_subset (Fin.forall_fin_two.2
            ⟨subset_union_left, subset_union_right⟩))
            (union_subset (subset_iUnion_of_subset (0 : Fin 2) Subset.rfl)
              (subset_iUnion_of_subset (1 : Fin 2) Subset.rfl))
        rw [FramedLink.support_union, FramedLink.support_union, hm2, FramedLink.support_map,
          FramedLink.support_map, hsuppγ, hc2, image_union, funext hmer]
        simp only [slice, SimpleClosedCurve.range, ← range_comp, Function.comp_def]
        ac_rfl
      · intro i t
        refine eq_colour_union (L₁ := K₂) (L₂ := C₂) (P₁ := QS) (P₂ := fun _ => S₀) hd₂
          (fun i t => eq_colour_union (L₁ := L) (L₂ := δ.sliceLink τc hwc) (P₁ := fun _ => X)
            (P₂ := fun _ => π) (col := colS ∘ fS) _
            (fun i t => (hSL _ (L.proj_band_mem_image i t)).symm) (fun i t => (hSc (δ t)).symm)
            i t)
          (fun i t => ?_) i t
        show S₀ = colS (C₂.band i t).proj
        rw [hB₂, hD₂, tangentMap_straightTube_tubeCover dS hpc, hp.apply_zero]
        exact (hS₀ _).symm
      · intro i t
        refine eq_colour_union (L₁ := M₂.map hτ'.isLocalDiffeomorph.contMDiff
          hτ'.isOpenEmbedding.injective hτo.injective_mfderiv) (L₂ := LS') (P₁ := ![S₀, π])
          (P₂ := fun _ => X) (hdis M₂) (Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩)
          (fun i t => (hLS'band i t).symm) i t
        · show S₀ = colS (τ (SolidTorus.cover (SolidTorus.windingCurve 1 0 0 t)))
          rw [hline]
          exact (hS₀ _).symm
        · show π = colS ((tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ
            (M₂.band (1 : Fin 2) t)).proj)
          rw [hmer]
          exact (hSc (δ t)).symm
    have h₂ : threadEach NS.orientation a (LS.union CS hSd) (Fin.append (fun _ => X) fun _ => S₀) =
        threadEach NS.orientation a
          ((C₀.map hτ'.isLocalDiffeomorph.contMDiff hτ'.isOpenEmbedding.injective
            hτo.injective_mfderiv).union LS' (hdis C₀))
          (Fin.append (fun _ => S₀) fun _ => X) := by
      have hC₀ : ∀ t, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ (C₀.band (0 : Fin 1) t) =
          CS.band (Fin.cast hCS.symm 0) t := fun t => by
        rw [hCS₀, ← hu]
        exact hcoreB u t
      have hCSi : ∀ i : Fin CS.numComponents, i = Fin.cast hCS.symm 0 := fun i =>
        Fin.ext (by have := i.isLt; simp; omega)
      refine threadEach_eq_of_colouring ?_ colS ?_ ?_
      · have hcs : CS.support = (C₀.map hτ'.isLocalDiffeomorph.contMDiff
            hτ'.isOpenEmbedding.injective hτo.injective_mfderiv).support := by
          show (⋃ i, range (CS.band i)) = ⋃ _ : Fin 1, range _
          refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun i => ?_)
          · rw [hCSi i, ← funext hC₀]
            exact subset_iUnion_of_subset (0 : Fin 1) Subset.rfl
          · obtain rfl := Subsingleton.elim i 0
            exact subset_iUnion_of_subset _ (congrArg range (funext hC₀)).subset
        rw [FramedLink.support_union, FramedLink.support_union, hLS, hcs, union_comm]
        exact congrArg _ (FramedLink.support_map _ _ _ _).symm
      · intro i t
        refine eq_colour_union (L₁ := LS) (L₂ := CS) (P₁ := fun _ => X) (P₂ := fun _ => S₀) hSd
          (fun i t => ?_) (fun i t => ?_) i t
        · obtain ⟨y, hy, hyi⟩ : LS.band i t ∈
              tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) fS '' L.support :=
            hLS ▸ mem_iUnion.2 ⟨i, t, rfl⟩
          show X = colS (LS.band i t).proj
          rw [← hyi]
          exact (hSL _ (mem_image_of_mem _ hy)).symm
        · show S₀ = colS (CS.band i t).proj
          rw [hCSi i, hCS₀]
          exact (hS₀ _).symm
      · intro i t
        refine eq_colour_union (L₁ := C₀.map hτ'.isLocalDiffeomorph.contMDiff
          hτ'.isOpenEmbedding.injective hτo.injective_mfderiv) (L₂ := LS') (P₁ := fun _ => S₀)
          (P₂ := fun _ => X) (hdis C₀) (fun i t => ?_) (fun i t => (hLS'band i t).symm) i t
        show S₀ = colS (τ (SolidTorus.cover (SolidTorus.windingCurve 1 0 0 t)))
        rw [hline]
        exact (hS₀ _).symm
    rw [h₁, h₂]
    refine ((congrArg ΦS (hΨ M₂ ![S₀, π] (hdis M₂))).trans ?_).trans
      (congrArg (_ * ·) (congrArg ΦS (hΨ C₀ (fun _ => S₀) (hdis C₀))).symm)
    rw [SolidTorus.threadEach_coverLink_movedCoreMeridian (show (0 : ℝ) < 3 by norm_num)
      one_ne_zero hη n π, map_smul, map_smul, smul_eq_mul]
    exact congrArg (_ * ·)
      (congrArg ΦS (congrArg Ψ (SolidTorus.threadEach_coverLink_core hu0 S₀).symm))
  rw [hstart]
  refine (show ΦG (threadEach NG.orientation a (KG δ) QG) = _ from hsum).trans ?_
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (by omega)) fun n hn hnj => by
    rw [hterm, hπ n (by have := Finset.mem_range.1 hn; omega), if_neg hnj, zero_mul, mul_zero],
    hterm, hπ j hj, if_pos rfl, one_mul, htorus, mul_assoc]

/-- The slice of the handle closed round the circle is the straight strand of colour `j`, up to a
factor that is independent of the colour and of the link beside it. -/
theorem exists_apply_slice_eq_straight {r : ℕ} {a : ℂˣ} (hr : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (4 * r)) (g : ℕ) (G S : ClosedOrientedManifold 2)
    (NG NS : ClosedOrientedManifold 3) [ConnectedSpace NG.carrier] [ConnectedSpace NS.carrier]
    (hG : IsSurfaceOfType (g + 1) 0 G.carrier) (hS : IsSurfaceOfType g 0 S.carrier)
    (dG : (G.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ NG.carrier)
    (dS : (S.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ NS.carrier)
    (hdG : IsOrientationPreserving (G.orientation.prod TQFT.circleOrientation) NG.orientation dG)
    (hdS : IsOrientationPreserving (S.orientation.prod TQFT.circleOrientation) NS.orientation dS)
    (x₀ : S.carrier) (e : puncturedOpens ({x₀} : Finset S.carrier) → G.carrier)
    (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e) (hei : Function.Injective e)
    (heo : IsOrientationPreserving (S.orientation.restrict (puncturedOpens {x₀})) G.orientation e)
    (c : SimpleClosedCurve (𝓡 2) (puncturedOpens ({x₀} : Finset S.carrier)))
    (hc : c.IsPeripheralAt x₀) (l : SimpleClosedCurve (𝓡 2) G.carrier)
    (hl : Disjoint l.range (range e)) (hln : IsConnected (l.range)ᶜ)
    (ΦG : SkeinModule NG.orientation ℂ a →ₗ[ℂ] ℂ) (ΦS : SkeinModule NS.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦG : ∀ (K : FramedLink (𝓡 3) NG.carrier) v,
      NG.IsPairValue (2 * r) a K v → v = ΦG (SkeinModule.mk NG.orientation ℂ a K))
    (hΦS : ∀ (K : FramedLink (𝓡 3) NS.carrier) v,
      NS.IsPairValue (2 * r) a K v → v = ΦS (SkeinModule.mk NS.orientation ℂ a K))
    (τc τl : Circle) {wc wl : EuclideanSpace ℝ (Fin 1)} (hwc : wc ≠ 0) (hwl : wl ≠ 0) :
    ∃ Λ : ℂ, Λ ≠ 0 ∧ ∀ (j : ℕ), Even j → j ≤ r - 2 → ∀ π q : ℂ[X],
      (∀ i : ℕ, i ≤ r - 2 → π.eval (GenusOneSpace.meridianEigenvalue a i) =
        if i = j then 1 else 0) →
      (∀ i : ℕ, i ≤ r - 2 → q.eval (GenusOneSpace.meridianEigenvalue a i) =
        if i = j / 2 then 1 else 0) →
      ∀ L : FramedLink ((𝓡 2).prod (𝓡 1)) (puncturedOpens ({x₀} : Finset S.carrier) × Circle),
      (∀ p ∈ L.image, p.2 ≠ τc) →
      ∀ (LG CG : FramedLink (𝓡 3) NG.carrier) (hGd : Disjoint LG.image CG.image)
        (LS CS : FramedLink (𝓡 3) NS.carrier) (hSd : Disjoint LS.image CS.image),
      LG.support = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) (dG ∘ Prod.map e id) '' L.support →
      LS.support = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) (dS ∘ Prod.map Subtype.val id) '' L.support →
      ∀ hCG : CG.numComponents = 2,
      (∀ t, CG.band (Fin.cast hCG.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
        ⟨(e (c t), τc), ((0 : EuclideanSpace ℝ (Fin 2)), wc)⟩) →
      (∀ t, CG.band (Fin.cast hCG.symm 1) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
        ⟨(l t, τl), ((0 : EuclideanSpace ℝ (Fin 2)), wl)⟩) →
      ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ∀ hCS : CS.numComponents = 1,
      (∀ t, CS.band (Fin.cast hCS.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dS
        ⟨(x₀, Circle.exp (2 * Real.pi * t)), (v, (0 : EuclideanSpace ℝ (Fin 1)))⟩) →
      ΦG (SkeinModule.threadEach NG.orientation a (LG.union CG hGd)
          (Fin.append (fun _ => X) fun i => if (i : ℕ) = 0 then π else q)) =
        Λ * ΦS (SkeinModule.threadEach NS.orientation a (LS.union CS hSd)
          (Fin.append (fun _ => X) fun _ => Chebyshev.S ℂ (j : ℤ))) := by
  classical
  -- the outside of the projection of a link is a neighbourhood of the point
  let proj : puncturedOpens ({x₀} : Finset S.carrier) × Circle → S.carrier := fun p => p.1
  have hnhds : ∀ L L' : FramedLink ((𝓡 2).prod (𝓡 1))
      (puncturedOpens ({x₀} : Finset S.carrier) × Circle),
      (proj '' L.image ∪ proj '' L'.image)ᶜ ∈ 𝓝 x₀ := fun L L' => by
    have hproj : Continuous proj := continuous_subtype_val.comp continuous_fst
    refine ((L.isCompact_image.image hproj).union
      (L'.isCompact_image.image hproj)).isClosed.isOpen_compl.mem_nhds ?_
    rintro (⟨y, -, hy⟩ | ⟨y, -, hy⟩) <;>
      exact y.1.2 (by simpa [puncturedOpens, proj] using hy)
  have key := fun L L' => exists_apply_slice_eq_straight_of_nhds hr ha g G S NG NS hG hS dG dS hdG
    hdS x₀ e he hei heo c hc l hl hln ΦG ΦS hΦG hΦS τc τl hwc hwl (hnhds L L')
  by_cases hex : ∃ (j : ℕ) (π q : ℂ[X]), Even j ∧ j ≤ r - 2 ∧
      (∀ i : ℕ, i ≤ r - 2 → π.eval (GenusOneSpace.meridianEigenvalue a i) =
        if i = j then 1 else 0) ∧
      (∀ i : ℕ, i ≤ r - 2 → q.eval (GenusOneSpace.meridianEigenvalue a i) =
        if i = j / 2 then 1 else 0) ∧
      ∃ L : FramedLink ((𝓡 2).prod (𝓡 1)) (puncturedOpens ({x₀} : Finset S.carrier) × Circle),
      (∀ p ∈ L.image, p.2 ≠ τc) ∧
      ∃ (LG CG : FramedLink (𝓡 3) NG.carrier) (_ : Disjoint LG.image CG.image)
        (LS CS : FramedLink (𝓡 3) NS.carrier) (hSd : Disjoint LS.image CS.image),
      LG.support = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) (dG ∘ Prod.map e id) '' L.support ∧
      LS.support = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) (dS ∘ Prod.map Subtype.val id) '' L.support ∧
      (∃ hCG : CG.numComponents = 2,
      (∀ t, CG.band (Fin.cast hCG.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
        ⟨(e (c t), τc), ((0 : EuclideanSpace ℝ (Fin 2)), wc)⟩) ∧
      ∀ t, CG.band (Fin.cast hCG.symm 1) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
        ⟨(l t, τl), ((0 : EuclideanSpace ℝ (Fin 2)), wl)⟩) ∧
      (∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ ∃ hCS : CS.numComponents = 1,
      ∀ t, CS.band (Fin.cast hCS.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dS
        ⟨(x₀, Circle.exp (2 * Real.pi * t)), (v, (0 : EuclideanSpace ℝ (Fin 1)))⟩) ∧
      ΦS (threadEach NS.orientation a (LS.union CS hSd)
        (Fin.append (fun _ => X) fun _ => Chebyshev.S ℂ (j : ℤ))) ≠ 0
  · obtain ⟨j₀, π₀, q₀, hje₀, hj₀, hπ₀, hq₀, L₀, hL₀, LG₀, CG₀, hGd₀, LS₀, CS₀, hSd₀, hLG₀, hLS₀,
      ⟨hCG₀, hc₀, hl₀⟩, ⟨v₀, hv₀, hCS₀, hs₀⟩, hne⟩ := hex
    obtain ⟨Λ, hΛ, h⟩ := key L₀ L₀
    refine ⟨Λ, hΛ, fun j hje hj π q hπ hq L hL LG CG hGd LS CS hSd hLG hLS hCG hb₀ hb₁ v hv hCS
      hs => ?_⟩
    obtain ⟨Λ', -, h'⟩ := key L₀ L
    have e₁ := h j₀ hje₀ hj₀ π₀ q₀ hπ₀ hq₀ L₀ hL₀
      (fun p hp hO => hO (.inl ⟨p, hp, rfl⟩)) LG₀ CG₀ hGd₀ LS₀ CS₀ hSd₀ hLG₀ hLS₀ hCG₀ hc₀ hl₀ v₀
      hv₀ hCS₀ hs₀
    have e₂ := h' j₀ hje₀ hj₀ π₀ q₀ hπ₀ hq₀ L₀ hL₀
      (fun p hp hO => hO (.inl ⟨p, hp, rfl⟩)) LG₀ CG₀ hGd₀ LS₀ CS₀ hSd₀ hLG₀ hLS₀ hCG₀ hc₀ hl₀ v₀
      hv₀ hCS₀ hs₀
    rw [mul_right_cancel₀ hne (e₁.symm.trans e₂)]
    exact h' j hje hj π q hπ hq L hL (fun p hp hO => hO (.inr ⟨p, hp, rfl⟩)) LG CG hGd LS CS hSd
      hLG hLS hCG hb₀ hb₁ v hv hCS hs
  · refine ⟨1, one_ne_zero, fun j hje hj π q hπ hq L hL LG CG hGd LS CS hSd hLG hLS hCG hb₀ hb₁ v
      hv hCS hs => ?_⟩
    obtain ⟨Λ, -, h⟩ := key L L
    have e₁ := h j hje hj π q hπ hq L hL (fun p hp hO => hO (.inr ⟨p, hp, rfl⟩)) LG CG hGd LS CS hSd
      hLG hLS hCG hb₀ hb₁ v hv hCS hs
    have h0 : ΦS (threadEach NS.orientation a (LS.union CS hSd)
        (Fin.append (fun _ => X) fun _ => Chebyshev.S ℂ (j : ℤ))) = 0 := not_not.1 fun h0 =>
      hex ⟨j, π, q, hje, hj, hπ, hq, L, hL, LG, CG, hGd, LS, CS, hSd, hLG, hLS,
        ⟨hCG, hb₀, hb₁⟩, ⟨v, hv, hCS, hs⟩, h0⟩
    rw [e₁, h0, mul_zero, mul_zero]

end Canon
