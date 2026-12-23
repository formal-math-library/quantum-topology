/-
Pair values under homotopies and reversals of framed loops.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Manifold.CircleExp
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Isotopy
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Reparam
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Value

/-!
# Pair values under homotopies of framed loops

Framed loops in a closed three-manifold that move through embedded disjoint loops, framed
transversally at every moment, keep their value beside a surgery link; so do loops that are
shifted or run backwards, for weights that agree on dual classes.

## Main results

* `HandleCalculus.HasPairValue.of_framingHomotopy`: fixed loops, moving framings.
* `HandleCalculus.HasPairValue.of_bandHomotopy`: moving loops and framings.
* `HandleCalculus.HasPairValue.of_reparam`: shifted and reversed loops.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter
open scoped Manifold ContDiff Topology
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree
  AmbientIsotopy CircleReparam differential qdim)

namespace HandleCalculus

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The velocity of the loop under a band. -/
def bandVelocity {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
    (T : ℝ → TangentBundle (𝓡 3) M) (t : ℝ) : E3 :=
  differential 𝓘(ℝ, ℝ) (𝓡 3) (fun s => (T s).proj) t (1 : ℝ)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]

/-- Deforming the framings of loops beside a link keeps their number. -/
theorem pairSum_eq_of_areFramingsHomotopic {F K : SpatialFramedLink}
    (hd : Disjoint K.toFramedLink.image F.toFramedLink.image)
    {v : Fin K.numComponents → ℝ → E3} (hv : ∀ i, Canon.IsFraming (K.curve i) (v i))
    (h : ∀ i, Canon.AreFramingsHomotopic (K.curve i) (K.framing i) (v i))
    (W : Fin K.numComponents → SimpleClass C → k) :
    pairSum k F { K with framing := v, isFraming := hv } W = pairSum k F K W := by
  classical
  set K' : SpatialFramedLink := { K with framing := v, isFraming := hv }
  have hK := isApart_of_disjoint hd
  have hK' : K'.IsApart F := hK
  have hiso : (K.join F hK).IsIsotopicVia (K'.join F hK') (Equiv.refl _) := by
    refine ⟨.refl, fun _ => ⟨id, contDiff_id, fun _ => by simp, fun _ => rfl⟩, fun i s => ?_,
      fun i => ?_⟩
    · rfl
    · show Canon.AreFramingsHomotopic ((K'.join F hK').curve i)
        (fun s => fderiv ℝ (fun x : E3 => x) ((K.join F hK).curve i s) ((K.join F hK).framing i s))
        ((K'.join F hK').framing i)
      simp only [fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
      induction i using Fin.addCases with
      | left i =>
        simp only [SpatialFramedLink.join, Fin.append_left, K']
        exact h i
      | right i =>
        simp only [SpatialFramedLink.join, Fin.append_right, K']
        exact (F.isFraming i).homotopic_refl
  obtain ⟨d, hd₁⟩ := (K.join F hK).exists_isNumberedDiagram
  obtain ⟨d', hd₂⟩ := (K'.join F hK').exists_isNumberedDiagram
  rw [pairSum_eq_weightedSum (K := K') W hK' hd₂, pairSum_eq_weightedSum W hK hd₁]
  exact (weightedSum_eq_of_isIsotopicVia hiso
    (Fin.append W fun _ (s : SimpleClass C) => qdim k s.rep) hd₁ hd₂).symm

variable [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep] {Y : ClosedOrientedManifold 3}
  {m : ℕ} {T T' : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier} {W : Fin m → SimpleClass C → k}
  {z : k}

/-- Loops with framings moving through transverse fields keep their value. -/
theorem HasPairValue.of_framingHomotopy (h : HasPairValue Y T W z)
    (G : ℝ → Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier)
    (hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3).tangent ∞ fun q : ℝ × ℝ => G q.1 i q.2)
    (hper : ∀ u i, Periodic (G u i) 1) (hproj : ∀ u i t, (G u i t).proj = (T i t).proj)
    (hind : ∀ u i t, LinearIndependent ℝ ![bandVelocity (T i) t, ((G u i t).2 : E3)])
    (h0 : ∀ i t, G 0 i t = T i t) (h1 : ∀ i t, G 1 i t = T' i t) : HasPairValue Y T' W z := by
  obtain ⟨F, K, e, ⟨hd, τ, ψ, σ, hτ, g, hK⟩, rfl⟩ := h
  set P : E3 → Y.carrier := ψ ∘ toSphereThree
  have hoff : ∀ p t, K.curve p t ∉ F.toLink.image := fun p t hm =>
    disjoint_left.1 hd (K.toFramedLink.proj_band_mem_image p t)
      ((image_toFramedLink F).symm ▸ hm)
  have hP : ∀ p t, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P (K.curve p t) := fun p t =>
    g.isLocalDiffeomorphAt_comp_toSphereThree (hoff p t)
  have hbij : ∀ p t, Bijective (differential (𝓡 3) (𝓡 3) P (K.curve p t)) := fun p t =>
    Canon.bijective_differential (hP p t) (by simp)
  have hbase : ∀ u p t, (G u (e.symm p) t).proj = P (K.curve p t) := fun u p t => by
    rw [hproj, ← congrArg Bundle.TotalSpace.proj (hK (e.symm p) t), e.apply_symm_apply]
    rfl
  choose f hf using fun u p t => (hbij p t).2 ((G u (e.symm p) t).2 : E3)
  -- the framings read in space
  have hG' : ∀ u p t, tangentMap (𝓡 3) (𝓡 3) P ⟨K.curve p t, f u p t⟩ = G u (e.symm p) t :=
    fun u p t => Bundle.TotalSpace.ext (hbase u p t).symm (heq_of_eq (hf u p t))
  have hKt : ∀ p t, tangentMap (𝓡 3) (𝓡 3) P ⟨K.curve p t, K.framing p t⟩ = T (e.symm p) t :=
    fun p t => by
      have := hK (e.symm p) t
      rw [e.apply_symm_apply] at this
      exact this
  have hf0 : ∀ p t, f 0 p t = K.framing p t := fun p t => (hbij p t).1 <| by
    rw [hf]
    exact eq_of_heq (Bundle.TotalSpace.mk.inj ((h0 _ t).trans (hKt p t).symm)).2
  have hsm : ∀ p, ContDiff ℝ ∞ (uncurry fun u t => f u p t) := fun p => by
    refine contDiff_iff_contDiffAt.2 fun q => contMDiffAt_iff_contDiffAt.1 ?_
    have hl := hP p q.2
    set L := hl.localInverse
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞
        (fun x : ℝ × ℝ => (tangentMapWithin (𝓡 3) (𝓡 3) L L.source (G x.1 (e.symm p) x.2)).2) q := by
      have hopen := hl.localInverse_open_source
      have hmem : (G q.1 (e.symm p) q.2).proj ∈ L.source := by
        rw [hbase]; exact hl.localInverse_mem_source
      refine (contMDiff_snd_tangentBundle_modelSpace E3 (𝓡 3)).contMDiffAt.comp q ?_
      refine ContMDiffAt.comp (g := tangentMapWithin (𝓡 3) (𝓡 3) L L.source) q ?_
        (hG (e.symm p) q)
      exact ((hl.contmdiffOn_localInverse.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
        hopen.uniqueMDiffOn) _ hmem).contMDiffAt
          ((hopen.preimage (FiberBundle.continuous_proj E3 _)).mem_nhds hmem)
    have h2 : (uncurry fun u t => f u p t) =ᶠ[𝓝 q] fun x : ℝ × ℝ =>
        (tangentMapWithin (𝓡 3) (𝓡 3) L L.source (G x.1 (e.symm p) x.2)).2 := by
      have hc : Continuous fun x : ℝ × ℝ => K.curve p x.2 :=
        (K.smooth p).continuous.comp continuous_snd
      filter_upwards [(hc.tendsto q).eventually hl.localInverse_eventuallyEq_left.eventuallyEq_nhds,
        (hc.tendsto q).eventually ((hl.contMDiffAt.continuousAt).preimage_mem_nhds
          (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source))] with x hx hxs
      have hd1 : MDifferentiableAt (𝓡 3) (𝓡 3) L (P (K.curve p x.2)) :=
        (hl.contmdiffOn_localInverse.contMDiffAt
          (hl.localInverse_open_source.mem_nhds hxs)).mdifferentiableAt (by simp)
      rw [← hG', tangentMapWithin_eq_tangentMap
        (hl.localInverse_open_source.uniqueMDiffOn _ hxs) hd1,
        ← tangentMap_comp_at _ hd1 ((hP p x.2).mdifferentiableAt (by simp))]
      show f x.1 p x.2 = mfderiv (𝓡 3) (𝓡 3) (L ∘ P) (K.curve p x.2) (f x.1 p x.2)
      rw [hx.mfderiv_eq, mfderiv_id]
      rfl
    have h1' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) ∞
        (fun x : ℝ × ℝ =>
          ((tangentMapWithin (𝓡 3) (𝓡 3) L L.source (G x.1 (e.symm p) x.2)).2 : E3)) q :=
      h1.comp (f := fun x : ℝ × ℝ => x) q
        ((contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff).contMDiffAt)
    exact h1'.congr_of_eventuallyEq h2
  have hvel : ∀ p t, bandVelocity (T (e.symm p)) t =
      differential (𝓡 3) (𝓡 3) P (K.curve p t) (deriv (K.curve p) t) := fun p t => by
    have he : (fun s => (T (e.symm p) s).proj) = P ∘ K.curve p := funext fun s => by
      rw [← hproj 0, hbase]; rfl
    have hcu : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (K.curve p) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv (K.curve p) t)) :=
      hasMFDerivAt_iff_hasFDerivAt.2
        ((((K.smooth p).differentiable (by simp)) t).hasDerivAt.hasFDerivAt.congr_fderiv
          (ContinuousLinearMap.ext fun (a : ℝ) => rfl))
    unfold bandVelocity differential
    rw [he, (((hP p t).mdifferentiableAt (by simp)).hasMFDerivAt.comp t hcu).mfderiv]
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) P (K.curve p t)) (one_smul ℝ (deriv (K.curve p) t))
  have hframe : ∀ u p, Canon.IsFraming (K.curve p) (fun t => f u p t) := fun u p =>
    { smooth := (hsm p).comp (contDiff_const.prodMk contDiff_id)
      periodic := fun t => (hbij p (t + 1)).1 <| by
        rw [hf]
        have e1 : G u (e.symm p) (t + 1) = tangentMap (𝓡 3) (𝓡 3) P ⟨K.curve p (t + 1), f u p t⟩ := by
          rw [hper, ← hG', K.periodic p t]
        exact eq_of_heq (Bundle.TotalSpace.mk.inj e1).2
      ne_smul_deriv := fun t c e1 => by
        have h2 := hind u (e.symm p) t
        rw [hvel, ← hf u p t, e1, map_smul] at h2
        simpa using (LinearIndependent.pair_iff.1 h2 c (-1) (by simp)).2 }
  -- the new framed loops
  let v : Fin K.numComponents → ℝ → E3 := fun p t => f 1 p t
  refine ⟨F, { K with framing := v, isFraming := fun p => hframe 1 p }, e,
    ⟨hd.mono_left fun x hx => ?_, τ, ψ, σ, hτ, g, fun i t => ?_⟩, ?_⟩
  · obtain ⟨p, s, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    exact K.toFramedLink.proj_band_mem_image p s
  · refine (hG' 1 (e i) t).trans ?_
    rw [e.symm_apply_apply, h1]
  · rw [pairValue, pairValue]
    exact congrArg (· / Canon.RibbonValue.surgeryFactor k C F)
      (pairSum_eq_of_areFramingsHomotopic hd (fun p => hframe 1 p)
        (fun p => ⟨fun u t => f u p t, hsm p, fun u => hframe u p, funext (hf0 p), rfl⟩) _).symm

omit [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep] in
/-- A family of disjoint embedded loops in a closed three-manifold is followed, in some smooth
time, by orientation preserving diffeomorphisms. -/
theorem exists_diffeomorph_of_loopFamily (c : ℝ → Fin m → ℝ → Y.carrier)
    (hc : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, Periodic (c u i) 1)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i l s t, c u i s = c u l t → i = l ∧ ∃ n : ℤ, s = t + n)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (c u i) t (1 : ℝ) ≠ 0) :
    ∃ (Φ : ℝ → Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier) (σ : ℝ → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × Y.carrier => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × Y.carrier => (Φ p.1).symm p.2) ∧
      (∀ y, Φ 0 y = y) ∧ (Manifold.Orientation.ofOther Y.orientation).Preserves
        (Manifold.Orientation.ofOther Y.orientation) (Φ 1) ∧
      ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧ (∀ u, σ u ∈ Icc (0 : ℝ) 1) ∧
      ∀ u i t, Φ u (c 0 i t) = c (σ u) i t := by
  let : Unique (EuclideanSpace ℝ (Fin 0)) := ⟨⟨0⟩, fun x => Subsingleton.elim x 0⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin m) := ChartedSpace.ofDiscreteTopology
  have : IsManifold (𝓡 0) ∞ (Fin m) := IsManifold.of_discreteTopology _
  set g : ℝ → Circle := fun s => Circle.exp (2 * Real.pi * s)
  have hg : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ g := fun s =>
    (((ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity)) :
      ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph s)).comp _ _
        (Manifold.isLocalDiffeomorph_circleExp _)
  have hsurj : ∀ z : Circle, ∃ s, g s = z := fun z => ⟨Complex.arg z / (2 * Real.pi), by
    show Circle.exp _ = z
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  have hgeq : ∀ s t, g s = g t → ∃ n : ℤ, s = t + n := fun s t h => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    exact ⟨n, mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) (by linarith)⟩
  choose r hr using hsurj
  set F : ℝ × (Fin m × Circle) → Y.carrier := fun p => c p.1 p.2.1 (r p.2.2)
  have hF : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, F (u, (i, g s)) = c u i s := fun u hu i s => by
    obtain ⟨n, hn⟩ := hgeq _ _ (hr (g s))
    show c u i (r (g s)) = c u i s
    rw [hn, ← mul_one (n : ℝ)]
    exact (hper u hu i).int_mul n s
  have hev : ∀ u i s, (fun q : ℝ × (Fin m × ℝ) => c q.1 q.2.1 q.2.2) =ᶠ[𝓝 (u, (i, s))]
      fun q => c q.1 i q.2.2 := fun u i s => by
    filter_upwards [((isOpen_discrete {i}).preimage
      (continuous_fst.comp continuous_snd)).mem_nhds (show (u, (i, s)).2.1 ∈ ({i} : Set (Fin m))
        from rfl)] with q hq
    rw [show q.2.1 = i from hq]
  have hcs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 0).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
      fun q : ℝ × (Fin m × ℝ) => c q.1 i q.2.2 := fun i =>
    (hc i).comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
  have hG : ∀ i s, IsLocalDiffeomorphAt ((𝓡 0).prod 𝓘(ℝ, ℝ)) ((𝓡 0).prod (𝓡 1)) ∞
      (Prod.map id g) ((i : Fin m), s) := fun i s =>
    ((Diffeomorph.refl (𝓡 0) (Fin m) ∞).isLocalDiffeomorph i).prodMap (hg s)
  set N : Set (Fin m × Circle) := univ
  have hFs : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓡 0).prod (𝓡 1))) (𝓡 3) ∞ F
      (Icc (0 : ℝ) 1 ×ˢ N) := by
    rintro ⟨u, i, z⟩ ⟨hu, -⟩
    have hl : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 0).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ, ℝ).prod ((𝓡 0).prod (𝓡 1))) ∞ (Prod.map id (Prod.map id g)) (u, (i, r z)) :=
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph u).prodMap (hG i (r z))
    have e0 : Prod.map id (Prod.map id g) (u, (i, r z)) = (u, (i, z)) := by simp [hr]
    have h1 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod ((𝓡 0).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
        (fun q : ℝ × (Fin m × ℝ) => c q.1 q.2.1 q.2.2) univ (u, (i, r z)) :=
      ((hcs i).contMDiffAt.congr_of_eventuallyEq (hev u i (r z))).contMDiffWithinAt
    rw [← e0]
    have h2 := (h1.contMDiffAt univ_mem).comp_of_eq hl.localInverse_contMDiffAt
      hl.localInverse_eventuallyEq_left.self_of_nhds
      |>.contMDiffWithinAt (s := Icc (0 : ℝ) 1 ×ˢ N)
    refine h2.congr_of_eventuallyEq_of_mem ?_ (by simpa [N] using hu)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hl.localInverse_eventuallyEq_right,
      self_mem_nhdsWithin] with q hq hqN
    set a := hl.localInverse q
    have ha : Prod.map id (Prod.map id g) a = q := hq
    show F q = c a.1 a.2.1 a.2.2
    rw [← ha]
    exact hF _ ((congrArg Prod.fst ha : a.1 = q.1) ▸ hqN.1) _ _
  have hinj' : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (u, x)) N := by
    rintro u hu ⟨i, z⟩ - ⟨l, z'⟩ - e
    obtain ⟨rfl, n, hn⟩ := hinj u hu i l (r z) (r z') e
    refine Prod.ext rfl ?_
    rw [← hr z, ← hr z']
    show Circle.exp _ = Circle.exp _
    exact Circle.exp_eq_exp.2 ⟨n, by rw [hn]; ring⟩
  have himm' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ N,
      Injective (mfderiv ((𝓡 0).prod (𝓡 1)) (𝓡 3) (fun x => F (u, x)) x) := by
    rintro u hu ⟨i, z⟩ -
    have hci : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (c u i) (r z) :=
      ((hc i).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have hev' : (fun x : Fin m × ℝ => F (u, Prod.map id g x)) =ᶠ[𝓝 (i, r z)]
        fun x => c u i x.2 := by
      filter_upwards [((isOpen_discrete {i}).preimage continuous_fst).mem_nhds
        (show ((i, r z) : Fin m × ℝ).1 ∈ ({i} : Set (Fin m)) from rfl)] with x hx
      rw [show Prod.map id g x = (x.1, g x.2) from rfl, hF u hu, show x.1 = i from hx]
    have hFd : MDifferentiableAt ((𝓡 0).prod (𝓡 1)) (𝓡 3) (fun x => F (u, x)) (i, g (r z)) := by
      have := (hFs.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        (fun x (_ : x ∈ (univ : Set (Fin m × Circle))) => show (u, x) ∈ Icc (0 : ℝ) 1 ×ˢ N from
          ⟨hu, trivial⟩)) (i, g (r z)) trivial
      exact (this.contMDiffAt univ_mem).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (i, r z) hFd ((hG i (r z)).mdifferentiableAt (by simp))
    rw [show ((fun x => F (u, x)) ∘ Prod.map id g) = fun x => F (u, Prod.map id g x) from rfl,
      hev'.mfderiv_eq, show (fun x : Fin m × ℝ => c u i x.2) = c u i ∘ Prod.snd from rfl,
      mfderiv_comp (i, r z) hci mdifferentiableAt_snd, mfderiv_snd] at h1
    rw [← hr z]
    intro a b hab
    obtain ⟨a', rfl⟩ := (Canon.bijective_differential (hG i (r z)) (by simp)).2 a
    obtain ⟨b', rfl⟩ := (Canon.bijective_differential (hG i (r z)) (by simp)).2 b
    refine congrArg _ ?_
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (c u i) (r z) a'.2 =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (c u i) (r z) b'.2 :=
      (DFunLike.congr_fun h1 a').trans (hab.trans (DFunLike.congr_fun h1 b').symm)
    refine Prod.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a'.1 b'.1) ?_
    by_contra hne
    refine himm u hu i (r z) ?_
    set L : ℝ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (c u i) (r z)
    have h3 : L (a'.2 - b'.2) = 0 := (map_sub L a'.2 b'.2).trans (sub_eq_zero.2 h2)
    rw [show (a'.2 - b'.2 : ℝ) = (a'.2 - b'.2) • (1 : ℝ) from (mul_one _).symm, map_smul] at h3
    exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
  obtain ⟨Φ, σ, hΦ, hΦ', hΦ0, -, hσ, hσ0, hσ1, hσI, hfol⟩ :=
    Isotopy.exists_isotopy_of_family (I' := (𝓡 0).prod (𝓡 1)) (F := F) isOpen_univ hFs
      isCompact_univ subset_rfl hinj' himm' isOpen_univ fun _ _ _ _ => mem_univ _
  have hiso : Canon.IsIsotopicToIdIn (𝓡 3) univ (Φ 1) :=
    ⟨Φ, hΦ, hΦ', hΦ0, rfl, univ, isCompact_univ, subset_rfl, fun _ x hx =>
      absurd (mem_univ x) hx⟩
  refine ⟨Φ, σ, hΦ, hΦ', hΦ0, fun x => (Manifold.Orientation.preservesAt_iff_other _ _ _ x).2
    (hiso.isOrientationPreserving Y.orientation x), hσ, hσ0, hσ1, hσI, fun u i t => ?_⟩
  have h := hfol u (i, g t) trivial
  rwa [hF 0 ⟨le_rfl, zero_le_one⟩, hF _ (hσI u)] at h

/-- Loops moving through embedded disjoint loops with transverse framings keep their value. -/
theorem HasPairValue.of_bandHomotopy (h : HasPairValue Y T W z)
    (H : ℝ → Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier)
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3).tangent ∞ fun q : ℝ × ℝ => H q.1 i q.2)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, Periodic (H u i) 1)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i l s t, (H u i s).proj = (H u l t).proj →
      i = l ∧ ∃ n : ℤ, s = t + n)
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t,
      LinearIndependent ℝ ![bandVelocity (H u i) t, ((H u i t).2 : E3)])
    (h0 : ∀ i t, H 0 i t = T i t) (h1 : ∀ i t, H 1 i t = T' i t) : HasPairValue Y T' W z := by
  set c : ℝ → Fin m → ℝ → Y.carrier := fun u i t => (H u i t).proj
  have hc : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun q : ℝ × ℝ => c q.1 i q.2 :=
    fun i => (Bundle.contMDiff_proj _).comp (hH i)
  obtain ⟨Φ, σ, hΦ, hΦ', hΦ0, hpres, hσ, hσ0, hσ1, hσI, hfol⟩ :=
    exists_diffeomorph_of_loopFamily c hc (fun u hu i t => congrArg Bundle.TotalSpace.proj
      (hper u hu i t)) hinj fun u hu i t hzero => (hind u hu i t).ne_zero 0 hzero
  -- the loops carried to the last moment
  set P : ℝ → Y.carrier → Y.carrier := fun u y => Φ 1 ((Φ u).symm y)
  have hPs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y.carrier => P p.1 p.2 :=
    (Φ 1).contMDiff.comp hΦ'
  have hPd : ∀ u y, MDifferentiableAt (𝓡 3) (𝓡 3) (P u) y := fun u y =>
    ((Φ 1).contMDiff.comp (Φ u).symm.contMDiff).mdifferentiableAt (by simp)
  have hPinj : ∀ u y, Function.Injective (differential (𝓡 3) (𝓡 3) (P u) y) := fun u y =>
    (Canon.bijective_differential (((Φ u).symm.trans (Φ 1)).isLocalDiffeomorph y) (by simp)).1
  set G : ℝ → Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier :=
    fun u i t => tangentMap (𝓡 3) (𝓡 3) (P u) (H (σ u) i t)
  have hGp : ∀ u i t, (G u i t).proj = c 1 i t := fun u i t => by
    show Φ 1 ((Φ u).symm (c (σ u) i t)) = _
    rw [← hfol u i t, (Φ u).symm_apply_apply, hfol, hσ1]
  have hval : HasPairValue Y (fun i t => G 0 i t) W z := by
    obtain ⟨F, K, e, hP, hz⟩ := h
    refine ⟨F, K, e, hP.map (Φ 1) hpres fun i t => ?_, hz⟩
    show _ = tangentMap (𝓡 3) (𝓡 3) (P 0) (H (σ 0) i t)
    rw [hσ0, h0, show P 0 = ⇑(Φ 1) from funext fun y => congrArg (Φ 1)
      ((Φ 0).injective (((Φ 0).apply_symm_apply y).trans (hΦ0 y).symm))]
  refine hval.of_framingHomotopy G (fun i => ?_) (fun u i t => ?_)
    (fun u i t => (hGp u i t).trans (hGp 0 i t).symm) (fun u i t => ?_) (fun _ _ => rfl)
    fun i t => ?_
  · have hz : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
        fun q : ℝ × ℝ => (⟨q.1, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) (M := ℝ))).comp contMDiff_fst
    have h2 := (hPs.contMDiff_tangentMap (m := ∞) le_rfl).comp
      (contMDiff_equivTangentBundleProd_symm.comp (hz.prodMk
        ((hH i).comp ((hσ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))))
    refine h2.congr fun q => ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    have h3 : HasMFDerivAt (𝓡 3) (𝓡 3) (P q.1) (c (σ q.1) i q.2)
        ((mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × Y.carrier => P p.1 p.2)
          (q.1, c (σ q.1) i q.2)).comp ((0 : E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E3))) :=
      ((hPs.mdifferentiableAt (by simp)).hasMFDerivAt).comp (c (σ q.1) i q.2)
        ((hasMFDerivAt_const q.1 _).prodMk (hasMFDerivAt_id _))
    show mfderiv (𝓡 3) (𝓡 3) (P q.1) (c (σ q.1) i q.2) (H (σ q.1) i q.2).2 = _
    rw [h3.mfderiv]
    rfl
  · show tangentMap (𝓡 3) (𝓡 3) (P u) (H (σ u) i (t + 1)) = _
    rw [hper _ (hσI u)]
  · have e0 : (fun s => (G 0 i s).proj) = P u ∘ c (σ u) i := funext fun s =>
      (hGp 0 i s).trans (hGp u i s).symm
    have hci : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (c (σ u) i) t :=
      ((hc i).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have ev : bandVelocity (G 0 i) t = differential (𝓡 3) (𝓡 3) (P u) (c (σ u) i t)
        (bandVelocity (H (σ u) i) t) := by
      unfold bandVelocity differential
      rw [e0, mfderiv_comp t (hPd _ _) hci]
      rfl
    rw [ev]
    set L : E3 →L[ℝ] E3 := differential (𝓡 3) (𝓡 3) (P u) (c (σ u) i t)
    let w : E3 := (H (σ u) i t).2
    refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1
      (hind _ (hσI u) i t) a b (hPinj u (c (σ u) i t) ?_)
    show L (a • bandVelocity (H (σ u) i) t + b • w) = L 0
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  · show tangentMap (𝓡 3) (𝓡 3) (P 1) (H (σ 1) i t) = T' i t
    rw [hσ1, h1, show P 1 = id from funext fun y => (Φ 1).apply_symm_apply y, tangentMap_id]
    rfl

/-- Loops shifted and run backwards keep their value when the weights agree on dual classes. -/
theorem HasPairValue.of_reparam (h : HasPairValue Y T W z) (b ε : Fin m → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (t : SimpleClass C ≃ SimpleClass C)
    (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C))) (hv : ∀ s, qdim k (t s).rep = qdim k s.rep)
    (hW : ∀ i s, W i (t s) = W i s) :
    HasPairValue Y (fun i s => T i (b i + ε i * s)) W z := by
  obtain ⟨F, K, e, ⟨hd, τ, ψ, σ, hτ, g, hK⟩, rfl⟩ := h
  refine ⟨F, reparamLink K (fun p => b (e.symm p)) (fun p => ε (e.symm p)) fun p => hε _, e,
    ⟨hd.mono_left fun x hx => ?_, τ, ψ, σ, hτ, g, fun i s => ?_⟩, ?_⟩
  · obtain ⟨p, s, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    exact K.toFramedLink.proj_band_mem_image _ _
  · refine Eq.trans ?_ (hK i (b i + ε i * s))
    refine congrArg _ (congrArg (K.toFramedLink.band (e i)) ?_)
    show b (e.symm (e i)) + ε (e.symm (e i)) * s = _
    rw [e.symm_apply_apply]
  · rw [pairValue, pairValue]
    exact congrArg (· / Canon.RibbonValue.surgeryFactor k C F)
      (pairSum_reparamLink _ _ _ hd t ht hv _ fun p => hW _).symm

end HandleCalculus

end
