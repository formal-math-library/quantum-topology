/-
Values of nodes with reparametrised tubes.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelMap
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LinkSum
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.NodeValue
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Pair

/-!
# Nodes with reparametrised tubes

Rotating the circles of the tubes and running some of them backwards gives, read in space, the
loops shifted and some of them reversed.  When the weight is the same on dual classes this keeps
the value.

## Main definitions

* `HandleCalculus.reparamLink`: framed loops in space shifted and reversed.

## Main results

* `HandleCalculus.pairSum_reparamLink`
* `HandleCalculus.HasNodeValue.of_isReparam`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink AmbientIsotopy CircleReparam qdim)

namespace HandleCalculus

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The line `t ↦ b + ε t` for a sign `ε` respects the period one. -/
theorem exists_int_affine {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (b t : ℝ) :
    ∃ m : ℤ, b + ε * (t + 1) = b + ε * t + m := by
  rcases hε with rfl | rfl
  · exact ⟨1, by push_cast; ring⟩
  · exact ⟨-1, by push_cast; ring⟩

/-- The framed loops with the loop `i` run as `t ↦ b i + ε i * t`. -/
def reparamLink (K : SpatialFramedLink) (b ε : Fin K.numComponents → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) : SpatialFramedLink where
  numComponents := K.numComponents
  curve i t := K.curve i (b i + ε i * t)
  smooth i := (K.smooth i).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  periodic i t := by
    obtain ⟨m, hm⟩ := exists_int_affine (hε i) (b i) t
    show K.curve i (b i + ε i * (t + 1)) = K.curve i (b i + ε i * t)
    rw [hm, ← mul_one (m : ℝ)]
    exact (K.periodic i).int_mul m _
  deriv_ne_zero i t := by
    have h := ((K.smooth i).differentiable (by simp) _).hasDerivAt.scomp t
      (((hasDerivAt_id t).const_mul (ε i)).const_add (b i))
    rw [show (fun t => K.curve i (b i + ε i * t)) = K.curve i ∘ fun t => b i + ε i * id t from rfl,
      h.deriv, mul_one]
    exact smul_ne_zero (by rcases hε i with h | h <;> simp [h]) (K.deriv_ne_zero i _)
  eq_imp i j s t h := by
    obtain ⟨rfl, m, hm⟩ := K.eq_imp i j _ _ h
    rcases hε i with h' | h' <;> rw [h'] at hm
    · exact ⟨rfl, m, by linarith⟩
    · exact ⟨rfl, -m, by push_cast; linarith⟩
  framing i t := K.framing i (b i + ε i * t)
  isFraming i :=
    { smooth := (K.isFraming i).smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
      periodic := fun t => by
        obtain ⟨m, hm⟩ := exists_int_affine (hε i) (b i) t
        show K.framing i (b i + ε i * (t + 1)) = K.framing i (b i + ε i * t)
        rw [hm, ← mul_one (m : ℝ)]
        exact (K.isFraming i).periodic.int_mul m _
      ne_smul_deriv := fun t c => by
        have h := ((K.smooth i).differentiable (by simp) _).hasDerivAt.scomp t
          (((hasDerivAt_id t).const_mul (ε i)).const_add (b i))
        rw [show (fun t => K.curve i (b i + ε i * t)) = K.curve i ∘ fun t => b i + ε i * id t
          from rfl, h.deriv, mul_one, smul_smul]
        exact (K.isFraming i).ne_smul_deriv _ _ }

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]

/-- Shifting and reversing loops beside a link keeps their number when the weights are the same
on dual classes. -/
theorem pairSum_reparamLink {F K : SpatialFramedLink} (b ε : Fin K.numComponents → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hd : Disjoint K.toFramedLink.image F.toFramedLink.image)
    (t : SimpleClass C ≃ SimpleClass C) (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C)))
    (hv : ∀ s, qdim k (t s).rep = qdim k s.rep) (W : Fin K.numComponents → SimpleClass C → k)
    (hW : ∀ i s, W i (t s) = W i s) :
    pairSum k F (reparamLink K b ε hε) W = pairSum k F K W := by
  classical
  have h := isApart_of_disjoint hd
  have h' : (reparamLink K b ε hε).IsApart F := fun i l s s' e => h i l _ s' e
  let R : Fin (K.join F h).numComponents → Bool :=
    Fin.append (fun i => decide (ε i = -1)) fun _ => false
  let G := (K.join F h).reverseComponents R
  let G' := (reparamLink K b ε hε).join F h'
  let c : Fin (K.numComponents + F.numComponents) → ℝ :=
    Fin.append (fun i => -(ε i * b i)) fun _ => 0
  let ρ : Fin G.numComponents → CircleReparam := fun i =>
    { toFun := fun s => s + c i
      smooth := contDiff_id.add contDiff_const
      deriv_pos := fun s => by simp
      map_add_one := fun s => by ring }
  have key : ∀ (i : Fin G.numComponents) s,
      G.curve i s = G'.curve i ((ρ i).toFun s) ∧
        G.framing i s = G'.framing i ((ρ i).toFun s) := by
    intro i s
    induction i using Fin.addCases with
    | left i =>
      simp only [G, G', R, ρ, c, SpatialFramedLink.reverseComponents,
        Canon.Link.reverseComponents, SpatialFramedLink.join, Fin.append_left]
      erw [Fin.append_left, Fin.append_left]
      rcases hε i with he | he
      · simp [reparamLink, he]
        norm_num
      · simp [reparamLink, he]
    | right i =>
      simp only [G, G', R, ρ, c, SpatialFramedLink.reverseComponents,
        Canon.Link.reverseComponents, SpatialFramedLink.join, Fin.append_right]
      erw [Fin.append_right, Fin.append_right]
      simp
  have hiso : G.IsIsotopicVia G' (Equiv.refl _) := by
    refine ⟨.refl, ρ, fun i s => (key i s).1, fun i => ?_⟩
    show Canon.AreFramingsHomotopic _ (fun s => fderiv ℝ (fun x => x) (G.curve i s) (G.framing i s))
      _
    simp only [fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
    show Canon.AreFramingsHomotopic (fun s => G'.curve i ((ρ i).toFun s)) (G.framing i)
      (fun s => G'.framing i ((ρ i).toFun s))
    rw [show (fun s => G'.curve i ((ρ i).toFun s)) = G.curve i from
        funext fun s => ((key i s).1).symm,
      show (fun s => G'.framing i ((ρ i).toFun s)) = G.framing i from
        funext fun s => ((key i s).2).symm]
    exact (G.isFraming i).homotopic_refl
  obtain ⟨d, hd₁⟩ := (K.join F h).exists_isNumberedDiagram
  obtain ⟨d', hd₂⟩ := G'.exists_isNumberedDiagram
  rw [pairSum_eq_weightedSum (K := reparamLink K b ε hε) W h' hd₂,
    pairSum_eq_weightedSum W h hd₁]
  refine Eq.trans (weightedSum_eq_of_isIsotopicVia hiso
    (Fin.append W fun _ (s : SimpleClass C) => qdim k s.rep) (hd₁.redirect R) hd₂).symm ?_
  refine weightedSum_redirect t ht _ R (fun i _ s => ?_) d
  induction i using Fin.addCases with
  | left i =>
    show Fin.append W (fun _ (s : SimpleClass C) => qdim k s.rep) (Fin.castAdd _ i) (t s) =
      Fin.append W (fun _ (s : SimpleClass C) => qdim k s.rep) (Fin.castAdd _ i) s
    simpa using hW i s
  | right i =>
    show Fin.append W (fun _ (s : SimpleClass C) => qdim k s.rep) (Fin.natAdd _ i) (t s) =
      Fin.append W (fun _ (s : SimpleClass C) => qdim k s.rep) (Fin.natAdd _ i) s
    simpa using hv s

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]

/-- Reparametrised tubes keep the value when the weight is the same on dual classes. -/
theorem HasNodeValue.of_isReparam {u : SimpleClass C → k} {c r : k} {N N' : Cerf.Node M}
    (hN : N.IsRegular) (hN' : N'.IsRegular) {o : Manifold.Orientation (𝓡 4) M} {z : k}
    (t : SimpleClass C ≃ SimpleClass C) (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C)))
    (hv : ∀ s, qdim k (t s).rep = qdim k s.rep) (hu : ∀ s, u (t s) = u s)
    (h : HasNodeValue u c r N o z) (hR : N.IsReparam N') : HasNodeValue u c r N' o z := by
  obtain ⟨Y, j, T, F, K, e, hj, hT, ⟨hd, τ, χ, ρ, hτ, g, hK⟩, rfl⟩ := h
  obtain ⟨hlow, hlevel, σ, hσ⟩ := hR
  choose a ε l hε hl htube using hσ
  have hj' := hj.of_low_eq hN hN' hlow hlevel
  let b : Fin K.numComponents → ℝ := fun p => a (e.symm p) / (2 * Real.pi)
  let K' := reparamLink K b (fun p => ε (e.symm p)) fun p => hε _
  have hd' : Disjoint K'.toFramedLink.image F.toFramedLink.image := by
    refine hd.mono_left fun x hx => ?_
    obtain ⟨p, s, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    exact K.toFramedLink.proj_band_mem_image _ _
  refine ⟨Y, j, fun q s => T (σ.symm q) (a (σ.symm q) / (2 * Real.pi) + ε (σ.symm q) * s), F, K',
    σ.symm.trans e, hj', fun q s => ?_, ⟨hd', τ, χ, ρ, hτ, g, fun q s => ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := σ.surjective q
    simp only [σ.symm_apply_apply, hT]
    obtain ⟨L, hL, hL1⟩ : ∃ L : ℂ →L[ℝ] ℂ, (L : ℂ → ℂ) = l i ∧ L 1 = 1 := by
      rcases hl i with h | h
      · exact ⟨ContinuousLinearMap.id ℝ ℂ, h.symm, rfl⟩
      · exact ⟨Complex.conjCLE, h ▸ rfl, map_one (starRingEnd ℂ)⟩
    let A : ℝ × ℂ → ℝ × ℂ := fun q => (a i + ε i * q.1, L q.2)
    have hA : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) A
        (2 * Real.pi * s, 0)
        (((ContinuousLinearMap.toSpanSingleton ℝ (ε i * 1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℂ)).prod (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) :=
      ((((hasDerivAt_id _).const_mul (ε i)).const_add (a i)).hasFDerivAt.hasMFDerivAt.comp _
        (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) _)).prodMk
          (L.hasMFDerivAt.comp _ (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) _))
    have htA : N'.tube (σ i) = N.tube i ∘ A := funext fun q => by
      show N'.tube (σ i) (q.1, q.2) = N.tube i (a i + ε i * q.1, L q.2)
      rw [htube, hL]
    have e1 : A (2 * Real.pi * s, 0) =
        (2 * Real.pi * (a i / (2 * Real.pi) + ε i * s), (0 : ℂ)) := by
      simp only [A, map_zero]
      congr 1
      field_simp
    unfold nodeBand
    rw [htA, mfderiv_comp _ ((hN.isTubeSystem.contMDiff i).mdifferentiableAt (by simp))
      hA.mdifferentiableAt, hA.mfderiv, Function.comp_apply, e1]
    refine congrArg (fun v => (⟨_, v⟩ : TangentBundle (𝓡 4) M)) (congrArg _ ?_)
    exact (Prod.ext (zero_smul ℝ (ε i * 1)) hL1).symm
  · refine Eq.trans ?_ (hK _ _)
    refine congrArg _ (congrArg (fun w => (K.toFramedLink.band (e (σ.symm q))) w) ?_)
    show a (e.symm (e (σ.symm q))) / (2 * Real.pi) + ε (e.symm (e (σ.symm q))) * s = _
    rw [e.symm_apply_apply]
  · have hsum : pairSum k F K' (fun _ => u) = pairSum k F K fun _ => u :=
      pairSum_reparamLink b _ _ hd t ht hv (fun _ => u) fun _ => hu
    rw [show N'.count = N.count from by simpa using (Fintype.card_congr σ).symm, pairValue,
      pairValue, hsum]

end HandleCalculus

end
