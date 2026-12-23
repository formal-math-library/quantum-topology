import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryFirstHomology
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CyclicExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.OddColourVanishing
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Topology.CircleCollapse
import Canon.Other.Proofs.QuantumInvariant.WRT.TracePolynomial
import Canon.Other.Proofs.Skein.GraphKnot

/-!
# Odd colours and knots winding oddly

Let a knot in a manifold wind an odd number of times under a map to the circle. In a presenting
diagram the degrees of the meridians of the surgery components are annihilated by the linking
matrix and give the winding of the knot as a combination of its linking numbers. The components of
odd degree thus link each surgery component evenly and the knot oddly, so the normalised traces
and the trace polynomial in an odd colour are zero. The graph knot of a loop winds once.

## Main results

* `Canon.ClosedOrientedManifold.IsLinkPresentedBy.eq_zero_of_windingSign`
* `Canon.ClosedOrientedManifold.IsTracePolynomial.eq_zero_of_windingSign`
* `Canon.ClosedOrientedManifold.IsTracePolynomial.eq_zero_of_isGraphKnot`
-/

noncomputable section

open Set Matrix
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

/-- Discarding the even weights of an integral combination does not change its parity. -/
lemma even_sum_filter_odd_iff {ι : Type*} [Fintype ι] (x y : ι → ℤ) :
    Even (∑ i ∈ Finset.univ.filter (fun i => Odd (x i)), y i) ↔ Even (∑ i, x i * y i) := by
  rw [Finset.sum_filter, ← ZMod.intCast_eq_zero_iff_even, ← ZMod.intCast_eq_zero_iff_even,
    Int.cast_sum, Int.cast_sum]
  refine Iff.of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun i _ => ?_))
  rw [Int.cast_mul]
  split_ifs with h
  · rw [ZMod.intCast_eq_one_iff_odd.2 h, one_mul]
  · rw [ZMod.intCast_eq_zero_iff_even.2 (Int.not_odd_iff_even.1 h), zero_mul, Int.cast_zero]

/-- The linking matrix of some components of a framed link is that part of its linking matrix. -/
theorem SpatialFramedLink.linkingMatrix_restrictTo (F : SpatialFramedLink)
    (C : Finset (Fin F.numComponents)) (i j : Fin (F.restrictTo C).numComponents) :
    (F.restrictTo C).linkingMatrix i j =
      F.linkingMatrix (C.orderEmbOfFin rfl i) (C.orderEmbOfFin rfl j) := by
  unfold SpatialFramedLink.linkingMatrix
  split_ifs with h h' h'
  · rfl
  · exact absurd (congrArg _ h) h'
  · exact absurd ((C.orderEmbOfFin rfl).injective h') h
  · rfl

/-- Off the diagonal the linking matrix has the linking numbers. -/
theorem SpatialFramedLink.linkingMatrix_of_ne (F : SpatialFramedLink)
    {i j : Fin F.numComponents} (h : i ≠ j) :
    F.linkingMatrix i j = F.toLink.linkingNumber h :=
  dif_neg h

namespace ClosedOrientedManifold

variable {N : ClosedOrientedManifold 3} {L : FramedLink (𝓡 3) N.carrier} {D : LinkDiagram}
  {S : Finset D.Component} {n : ℕ}

open Classical in
/-- A knot that winds an odd number of times under a map to the circle has normalised trace zero
in an odd colour. -/
theorem IsLinkPresentedBy.eq_zero_of_windingSign (h : N.IsLinkPresentedBy L D S)
    (hL : L.numComponents = 1) (f : C(N.carrier, Circle)) (hw : L.windingSign f = -1)
    (hn : Even n) {p : ℕ} {a : ℂˣ} {z : ℂ} (ht : D.IsNormalisedTrace S n p a z) : z = 0 := by
  obtain ⟨F, hF, strand, e, hv, he, τ, ψ, σ, hτ, g, L', hiso, ι, hι⟩ := h
  let T := S.map e.toEmbedding
  let B := F.blackboard hF.immersed
  let G := B.restrictTo T
  let o : Fin G.numComponents ↪ Fin F.numComponents := (T.orderEmbOfFin rfl).toEmbedding
  have hτ' : G.toLink.HasTubeFramings τ G.framingNumber := hτ
  have hA : ∀ i j, G.linkingMatrix i j = B.linkingMatrix (o i) (o j) :=
    B.linkingMatrix_restrictTo T
  -- the knot
  have hc : L'.numComponents = 1 := hiso.numComponents_eq.symm.trans hL
  let j₀ : Fin L'.numComponents := ⟨0, by omega⟩
  have hj : ∀ j, j = j₀ := fun j => Fin.ext (by have := j.isLt; show (j : ℕ) = 0; omega)
  set k := e (ι j₀).1
  have hkT : k ∉ T := fun hm => (ι j₀).2 (by
    obtain ⟨x, hx, hxe⟩ := Finset.mem_map.1 hm
    rwa [← e.injective hxe])
  have hout : Sᶜ = {(ι j₀).1} := by
    ext x
    rw [Finset.mem_compl, Finset.mem_singleton]
    refine ⟨fun hx => ?_, fun hx => hx ▸ (ι j₀).2⟩
    obtain ⟨j, hj'⟩ := ι.surjective ⟨x, hx⟩
    rw [← hj j, hj']
  have hoff : ∀ t, F.curve k t ∈ G.toLink.complement := Link.notMem_sublink_image hkT
  let w : ↥G.toLink.complement := ⟨F.curve k 0, hoff 0⟩
  let l : Path w w :=
    { toFun := fun t => ⟨F.curve k t, hoff t⟩
      continuous_toFun :=
        ((F.smooth k).continuous.comp continuous_subtype_val).subtype_mk _
      source' := rfl
      target' := Subtype.ext (by simpa using F.periodic k 0) }
  let γ := FundamentalGroup.map G.toLink.complementMap w
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
  have hne : ∀ i, k ≠ o i := fun i hh => hkT (hh ▸ T.orderEmbOfFin_mem rfl i)
  have hlk : ∀ i, (G.toLink.angleHom (G.toLink.complementMap w) γ).toAdd i =
      B.linkingMatrix k (o i) := fun i => by
    refine (G.toLink.isLinkingHom_angleHom w (F.curve k) (fun i => F.areDisjointLoops (hne i)) l
      (fun _ => rfl) i).trans ?_
    exact (B.linkingMatrix_of_ne (hne i)).symm
  -- the degrees of the meridians
  obtain ⟨φ, -, hker, hφ⟩ :=
    G.exists_homologyPresentation hτ' g (G.toLink.complementMap w)
  let χ : (Fin G.numComponents → ℤ) →+ ℤ := (MonoidHom.toAdditiveLeft
    (Abelianization.lift (windingHom f (g.exteriorMap (G.toLink.complementMap w))))).comp φ
  set x : Fin G.numComponents → ℤ := fun i => χ (Pi.single i 1)
  have hχ : ∀ v, χ v = ∑ i, x i * v i := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (v i) = v i • Pi.single (M := fun _ => ℤ) i 1 by
      simp [← Pi.single_smul], map_zsmul, smul_eq_mul, mul_comm]
  have hrow : ∀ j, ∑ i, x i * B.linkingMatrix (o j) (o i) = 0 := fun j => by
    have h0 : φ (G.linkingMatrix *ᵥ Pi.single j 1) = 0 := (hker _).2 ⟨_, rfl⟩
    have h1 : χ (G.linkingMatrix *ᵥ Pi.single j 1) = 0 := by
      show MonoidHom.toAdditiveLeft _ (φ _) = 0
      rw [h0, map_zero]
    rw [hχ] at h1
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
    rw [← hA, G.isSymm_linkingMatrix.apply i j, mulVec_single_one]
    rfl
  -- the winding of the knot
  let c : ℝ → Circle := fun t => f (L'.curve j₀ t)
  have hcurve : ∀ t, L'.curve j₀ t = ψ (toSphereThree (F.curve k t)) := fun t =>
    congrArg Bundle.TotalSpace.proj (hι j₀ t)
  have hc' : Continuous c :=
    f.continuous.comp (L'.isFramedLinkBand.contMDiff_proj j₀).continuous
  obtain ⟨θ, d, hθ, hθl, hθd⟩ := exists_angle hc' fun t =>
    congrArg (fun v : TangentBundle (𝓡 3) N.carrier => f v.proj)
      (L'.isFramedLinkBand.periodic j₀ t)
  have hsign : L.windingSign f = d.negOnePow := by
    rw [FramedLink.windingSign_eq_of_isIsotopic f.continuous hiso]
    refine (Finset.prod_eq_single j₀ (fun j _ hh => absurd (hj j) hh) fun hh =>
      absurd (Finset.mem_univ _) hh).trans ?_
    exact loopSign_eq_negOnePow (hasLogShift_of_angle hθ hθl hθd)
  have hwind : windingHom f (g.exteriorMap (G.toLink.complementMap w))
      (FundamentalGroup.map g.exteriorMap (G.toLink.complementMap w) γ) =
        Multiplicative.ofAdd d := by
    refine windingHom_of_lift f
      ((l.map G.toLink.complementMap.continuous).map g.exteriorMap.continuous)
      ⟨fun s => θ s, hθ.comp continuous_subtype_val⟩ (fun s => ?_) ?_
    · exact (hθl s).trans (congrArg f (hcurve s))
    · show θ (1 : ℝ) - θ (0 : ℝ) = _
      have := hθd 0
      rw [zero_add] at this
      rw [this]
      ring
  have hd : ∑ i, x i * B.linkingMatrix k (o i) = d := by
    simp only [← hlk]
    rw [← hχ]
    show (MonoidHom.toAdditiveLeft _) (φ _) = d
    rw [hφ γ]
    exact congrArg Multiplicative.toAdd hwind
  have hodd : Odd d := by
    rcases Int.even_or_odd d with hd' | hd'
    · rw [Int.negOnePow_even d hd', hw] at hsign
      exact absurd hsign (by decide)
    · exact hd'
  -- the components of odd degree
  set X := ((Finset.univ.filter fun i => Odd (x i)).map o).map e.symm.toEmbedding with hX
  have key : ∀ u, ∑ y ∈ X, B.linkingMatrix u (e y) =
      ∑ i ∈ Finset.univ.filter (fun i => Odd (x i)), B.linkingMatrix u (o i) := fun u => by
    rw [hX, Finset.sum_map, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (B.linkingMatrix u) (e.apply_symm_apply (o i))
  refine ht.eq_zero_of_linking_parity hv hF e he hn X (fun y hy => ?_) (fun y hy => ?_) ?_
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨s, hs, hse⟩ := Finset.mem_map.1 (T.orderEmbOfFin_mem rfl i)
    rw [show e.symm.toEmbedding (o i) = s from e.symm_apply_eq.2 hse.symm]
    exact hs
  · obtain ⟨j, hj'⟩ : ∃ j : Fin G.numComponents, o j = e y := by
      have hy' : e y ∈ Set.range (T.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_map_of_mem _ hy
      exact hy'
    have h0 := (even_sum_filter_odd_iff x fun i => B.linkingMatrix (o j) (o i)).2
      (by rw [hrow]; exact Even.zero)
    rw [← hj']
    exact (key (o j)).symm ▸ h0
  · rw [hout, Finset.sum_singleton]
    refine (key k).symm ▸ Int.not_even_iff_odd.1 fun h0 => ?_
    rw [even_sum_filter_odd_iff x fun i => B.linkingMatrix k (o i), hd] at h0
    exact Int.not_even_iff_odd.2 hodd h0

/-- The trace polynomial in an odd colour of a knot that winds an odd number of times under a map
to the circle is zero. -/
theorem IsTracePolynomial.eq_zero_of_windingSign {P : ℤ[T;T⁻¹]}
    (h : N.IsTracePolynomial L D S n P) (hL : L.numComponents = 1) (f : C(N.carrier, Circle))
    (hw : L.windingSign f = -1) (hn : Even n) : P = 0 := by
  obtain ⟨hD, t, ht, hP⟩ := h
  exact CyclicExpansion.unique hP ⟨0, fun α => α.elim0, fun α => α.elim0, 0, 6,
    fun p hp hpe => ⟨0, fun _ => by simp, fun a ha => by
      simp [cyclicTerm, hD.eq_zero_of_windingSign hL f hw hn (ht p hp hpe a ha)]⟩⟩

section GraphKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The trace polynomial in an odd colour of the graph knot of a loop is zero. -/
theorem IsTracePolynomial.eq_zero_of_isGraphKnot {P : ℤ[T;T⁻¹]} {x₀ : M}
    {γ : FundamentalGroup M x₀} {K : FramedLink (I.prod (𝓡 1)) (M × Circle)}
    (hK : IsGraphKnot x₀ γ K) (e : (M × Circle) ≃ₘ⟮I.prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (himm : ∀ x, Function.Injective (mfderiv (I.prod (𝓡 1)) (𝓡 3) e x))
    (h : N.IsTracePolynomial (K.map e.contMDiff e.injective himm) D S n P) (hn : Even n) :
    P = 0 := by
  obtain ⟨hK1, g, -, hg, -⟩ := hK
  refine h.eq_zero_of_windingSign hK1
    ⟨fun y => (e.symm y).2, continuous_snd.comp e.symm.continuous⟩ ?_ hn
  have hc : ∀ i t, (e.symm ((K.map e.contMDiff e.injective himm).curve i t)).2 =
      Circle.exp (2 * Real.pi * t) := fun i t => by
    show (e.symm (e (K.curve i t))).2 = _
    rw [e.symm_apply_apply]
    exact congrArg Prod.snd (hg i t)
  have h1 : ∀ i, loopSign (fun t => (e.symm ((K.map e.contMDiff e.injective himm).curve i t)).2) =
      -1 := fun i => by
    rw [loopSign_eq_negOnePow (k := 1) (hasLogShift_of_angle (θ := fun t => 2 * Real.pi * t)
      (by fun_prop) (fun t => (hc i t).symm) fun t => by push_cast; ring)]
    rfl
  show ∏ i, loopSign (fun t => (e.symm ((K.map e.contMDiff e.injective himm).curve i t)).2) = -1
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  show (-1 : ℤˣ) ^ K.numComponents = -1
  rw [hK1, pow_one]

end GraphKnot

end ClosedOrientedManifold

end Canon

end
