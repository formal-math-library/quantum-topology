import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt
import Canon.Other.Proofs.Lemmas.Manifold.Surface.HandleSumTimesCircle
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.VerticalCircle
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.BandEquation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.SliceExtend
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.StackedClosure
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceFrame
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SideLetters
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleCut
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType

/-!
# The trace equation

For bands through the base point whose cores have the product `γ`, the normalised trace of the
graph knot of `γ` is, up to a power of the twist of the colour with an exponent that sees neither
the level nor the colour, the trace on the slice of the product of the pairs of twists along the
bands over the dimension of the state space. The straight strand of colour `j` beside a skein of
the surface off the point is traded for the two slices of a handle, whose closure in the surface
of the next genus times the circle has the trace on the slice as value; the strand of colour zero
fixes the factor.

## Main definitions

* `Canon.BandDipole.raisedTimes`: the thickened part of the surface at the times of a half turn.

## Main results

* `Canon.BandDipole.finrank_mul_apply_union₂_eq_trace`: the value beside the straight strand.

* `Canon.BandDipole.exists_normalisedTrace_eq_trace_slice`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff Real

namespace Canon

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

/-- Beside each other two links, only the first unthreaded, thread by their framed points and the
colours of the second. -/
theorem threadEach_union_eq_of_support_eq {L L' K K' : FramedLink I M}
    (hd : Disjoint L.image K.image) (hd' : Disjoint L'.image K'.image)
    (hL : L.support = L'.support) (hK : K.support = K'.support)
    {P : Fin K.numComponents → R[X]} {P' : Fin K'.numComponents → R[X]}
    (hP : ∀ i j t, K.curve i 0 = K'.curve j t → P i = P' j) :
    threadEach o A (L.union K hd) (Fin.append (fun _ => X) P) =
      threadEach o A (L'.union K' hd') (Fin.append (fun _ => X) P') := by
  have hLi : L.image = L'.image := congrArg (Bundle.TotalSpace.proj '' ·) hL
  have hKi : K.image = K'.image := congrArg (Bundle.TotalSpace.proj '' ·) hK
  refine threadEach_eq_of_support_eq ?_ _ _ fun i j t h => ?_
  · rw [FramedLink.support_union, FramedLink.support_union, hL, hK]
  have h' : (Fin.append L.band K.band i 0).proj = (Fin.append L'.band K'.band j t).proj := h
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right] at h' ⊢
  · exact absurd (hLi ▸ FramedLink.mem_image.2 ⟨_, 0, rfl⟩ : _ ∈ L'.image)
      (fun hm => disjoint_left.1 hd' hm (FramedLink.mem_image.2 ⟨_, t, h'.symm⟩))
  · exact absurd (hKi ▸ FramedLink.mem_image.2 ⟨_, 0, rfl⟩ : _ ∈ K'.image)
      (fun hm => disjoint_left.1 hd' (FramedLink.mem_image.2 ⟨_, t, h'.symm⟩) hm)
  · exact hP _ _ t h'

section Union

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : ManifoldOrientation (𝓡 2) F}
  {N : ClosedOrientedManifold 3} {a : ℂˣ} {f : F × openUnitInterval → N.carrier}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  {o₂ : ManifoldOrientation I₂ M₂} {φ : M₂ → N.carrier}
  (hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ f) (hfi : Injective f)
  (hfo : IsOrientationPreserving (Skein.thickeningOrientation oF) N.orientation f)
  (hφ : ContMDiff I₂ (𝓡 3) ∞ φ) (hφi : Injective φ)
  (hφo : IsOrientationPreserving o₂ N.orientation φ) (hfφ : Disjoint (range f) (range φ))

/-- A link of the thickened surface beside threaded knots may be raised into the upper half. -/
theorem union₂_mk_eq_threadEach_raise (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval))
    (K : FramedLink I₂ M₂) (P : ℂ[X]) {LS : FramedLink (𝓡 3) N.carrier}
    (hLS : LS.support = tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (f ∘ Skein.raise) '' L.support)
    (hd : Disjoint LS.image (K.map hφ hφi hφo.injective_mfderiv).image) :
    union₂ ℂ a hf hfi hfo hφ hφi hφo hfφ (mk _ ℂ a L) (threadEach o₂ a K fun _ => P) =
      threadEach N.orientation a (LS.union (K.map hφ hφi hφo.injective_mfderiv) hd)
        (Fin.append (fun _ => X) fun _ => P) := by
  have hrs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Skein.raise : F × openUnitInterval → _) := Skein.contMDiff_raise
  let R := L.map hrs Skein.raise_injective
    (Skein.isOrientationPreserving_raise oF).injective_mfderiv
  have hR : R.IsIsotopic L := by
    refine Relation.EqvGen.trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_)
      (FramedLink.isIsotopic_map_vmap Skein.upperHalf L)
    rw [FramedLink.support_map, FramedLink.support_map, Skein.raise_eq_vmap]
  have hdis : Disjoint (R.map hf hfi hfo.injective_mfderiv).image
      (K.map hφ hφi hφo.injective_mfderiv).image := by
    refine hfφ.mono ?_ ?_ <;> rw [FramedLink.image_map] <;> exact image_subset_range _ _
  rw [← mk_eq_mk_of_isIsotopic hR, ← threadEach_X R,
    ← threadEach_union_map R K _ _ hf hfi hfo hφ hφi hφo hfφ hdis]
  refine threadEach_union_eq_of_support_eq _ _ ?_ rfl fun _ _ _ _ => rfl
  rw [hLS, FramedLink.support_map, FramedLink.support_map,
    tangentMap_comp (hf.mdifferentiable (by simp)) (hrs.mdifferentiable (by simp)), image_comp]

/-- Nothing beside knots threaded with one is the empty link. -/
theorem union₂_empty_threadEach_one (K : FramedLink I₂ M₂) :
    union₂ ℂ a hf hfi hfo hφ hφi hφo hfφ (mk _ ℂ a (FramedLink.emptyLink _ _))
        (threadEach o₂ a K fun _ => 1) =
      mk N.orientation ℂ a (FramedLink.emptyLink _ _) := by
  have hd : Disjoint (FramedLink.emptyLink (𝓡 3) N.carrier).image
      (K.map hφ hφi hφo.injective_mfderiv).image := by
    simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
  rw [union₂_mk_eq_threadEach_raise hf hfi hfo hφ hφi hφo hfφ (LS := FramedLink.emptyLink _ _)
    _ K 1 (by simp [FramedLink.support, FramedLink.emptyLink]) hd,
    ← TraceClosure.threadEach_one_eq_mk_emptyLink
      ((FramedLink.emptyLink (𝓡 3) N.carrier).union (K.map hφ hφi hφo.injective_mfderiv) hd)]
  refine congrArg _ (funext fun i => ?_)
  induction i using Fin.addCases with
  | left i => exact i.elim0
  | right i => exact Fin.append_right _ _ _

end Union

end SkeinModule

namespace BandDipole

open Skein (contMDiff_thicken isOrientationPreserving_thicken)

open QuantumRep StandardSurface HandlebodyProfile RegularFunction BHMVPlanar
open Skein.Encircling (loopEigen)

/-- The times of the upper half turn differ from one third of a turn. -/
theorem exp_ne_of_raise (h : openUnitInterval) :
    Circle.exp (2 * π * ((1 + (h : ℝ)) / 2)) ≠ Circle.exp (2 * π * (1 / 3)) := fun he => by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have hm' : (1 + (h : ℝ)) / 2 = 1 / 3 + m :=
    mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hm)
  obtain ⟨h0, h1⟩ := h.2
  rcases le_or_gt (1 : ℤ) m with hm1 | hm1
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast (show m ≤ 0 by omega)
    linarith

/-- A link raised above the slices of two curves has the value of the closure of its product with
the two threaded curves. -/
theorem apply_closure_mul_eq_threadEach {S : ClosedOrientedManifold 2}
    {N : ClosedOrientedManifold 3} (e : (S.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (he : IsOrientationPreserving (S.orientation.prod TQFT.circleOrientation) N.orientation e)
    {a : ℂˣ} (c l : SimpleClosedCurve (𝓡 2) S.carrier)
    (CG : FramedLink (𝓡 3) N.carrier) (hCG : CG.numComponents = 2)
    (hb₀ : ∀ t, CG.band (Fin.cast hCG.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) e
      ⟨(c t, Circle.exp (2 * π * (1 / 3))), ((0 : EuclideanSpace ℝ (Fin 2)),
        TQFT.circleVelocity (Circle.exp (2 * π * (1 / 3))) 1)⟩)
    (hb₁ : ∀ t, CG.band (Fin.cast hCG.symm 1) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) e
      ⟨(l t, Circle.exp (2 * π * (1 / 6))), ((0 : EuclideanSpace ℝ (Fin 2)),
        TQFT.circleVelocity (Circle.exp (2 * π * (1 / 6))) 1)⟩)
    (P Q : ℂ[X]) (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (S.carrier × openUnitInterval))
    {LG : FramedLink (𝓡 3) N.carrier} (hd : Disjoint LG.image CG.image)
    (hLG : LG.support =
      tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (TraceClosure.closureMap e ∘ Skein.raise) '' L.support) :
    TraceClosure.closure e he ℂ a (SkeinAlgebra.mk S.orientation ℂ a L *
        (aeval (SkeinAlgebra.mk S.orientation ℂ a c.flatLift) P *
          aeval (SkeinAlgebra.mk S.orientation ℂ a l.flatLift) Q)) =
      SkeinModule.threadEach N.orientation a (LG.union CG hd)
        (Fin.append (fun _ => X) fun i => if (i : ℕ) = 0 then P else Q) := by
  obtain ⟨LG', CG', hd', hCG', hsupp, hb₀', hb₁', heq⟩ :=
    TraceClosure.exists_threadEach_eq_closure_stack e he (a := a) c l L
  refine (heq P Q).symm.trans ?_
  have hband : ∀ i : Fin 2, CG'.band (Fin.cast hCG'.symm i) = CG.band (Fin.cast hCG.symm i) :=
    fun i => by
      fin_cases i
      · exact funext fun t => (hb₀' t).trans (hb₀ t).symm
      · exact funext fun t => (hb₁' t).trans (hb₁ t).symm
  refine SkeinModule.threadEach_union_eq_of_support_eq _ _ (hsupp.trans hLG.symm) ?_
    fun i i' t h => ?_
  · exact iUnion_congr_of_surjective (Fin.cast (hCG'.trans hCG.symm))
      (fun i => ⟨Fin.cast (hCG.trans hCG'.symm) i, rfl⟩)
      fun i => congrArg range (hband (Fin.cast hCG' i)).symm
  · have h' := CG.isFramedLinkBand.injective (Fin.cast (hCG'.trans hCG.symm) i) i' 0 t
      ((congrArg (·.proj) (congrFun (hband (Fin.cast hCG' i)) 0)).symm.trans h)
    rw [← h'.1]
    rfl

/-- Lagrange's polynomial of a colour at the eigenvalues of the meridian. -/
theorem eval_basis_meridianEigenvalue {r : ℕ} {a : ℂˣ} (ha : IsPrimitiveRoot a (4 * r)) (hr : 2 ≤ r)
    {k : ℕ} (hk : k ≤ r - 2) {i : ℕ} (hi : i ≤ r - 2) :
    (Lagrange.basis (Finset.range (r - 1)) (loopEigen a) k).eval
      (GenusOneSpace.meridianEigenvalue a i) = if i = k then 1 else 0 := by
  rw [show GenusOneSpace.meridianEigenvalue a (i : ℤ) = loopEigen a i by
    simp only [GenusOneSpace.meridianEigenvalue, loopEigen, zpow_neg,
      show (2 * (i : ℤ) + 2) = ((2 * i + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val]]
  split_ifs with h
  · subst h
    exact eval_basis_loopEigen ha (by omega)
  · exact Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_range.2 (by omega))

/-- The state space of a closed surface is not zero at a primitive root of order `4 r`. -/
theorem finrank_bhmvStateSpace_ne_zero (g : ℕ) {r : ℕ} (hr : 3 ≤ r) {a : ℂˣ}
    (ha : IsPrimitiveRoot a (4 * r)) :
    (Module.finrank ℂ (bhmvStateSpace ℂ a [g]) : ℂ) ≠ 0 := by
  have ha' : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by
    rw [← mul_assoc]
    exact IsPrimitiveRoot.coe_units_iff.2 ha
  have := finite_bhmvStateSpace (orderOf_pos_iff.1 (by rw [← ha.eq_orderOf]; omega)) (fun h => by
    have := Nat.le_of_dvd (by norm_num) (ha.dvd_of_pow_eq_one 4 h)
    omega) [g]
  have : ConnectedSpace (StandardCollar.surface g).carrier :=
    inferInstanceAs (ConnectedSpace (Surface g))
  obtain ⟨N, d, hd⟩ := (StandardCollar.surface g).exists_diffeomorph_prod_circle
  have : ConnectedSpace N.carrier := d.toHomeomorph.surjective.connectedSpace d.contMDiff.continuous
  obtain ⟨Φ, hΦ, -⟩ := N.exists_pairFunctional (p := 2 * r) (a := a) (by omega) ha'
  refine Nat.cast_ne_zero.2 fun h =>
    TraceClosure.apply_empty_ne_zero d hd (p := 2 * r) (by omega) ha' Φ hΦ ?_
  have := (Module.finrank_zero_iff (R := ℂ)).1 h
  rw [← TraceClosure.closure_one d hd]
  exact TraceClosure.apply_closure_eq_zero d hd (p := 2 * r) (by omega) ha'
    (StandardCollar.isBoundaryCollar g) Φ hΦ (Subsingleton.elim _ _)

section Raised

variable {g : ℕ} {F : TopologicalSpace.Opens (Surface g)}
  (hF : F ≤ puncturedOpens ({base g} : Finset (Surface g)))

/-- The thickened part of the surface, raised to the times of the upper half turn. -/
def raisedTimes (p : F × openUnitInterval) :
    puncturedOpens ({base g} : Finset (Surface g)) × Circle :=
  (TopologicalSpace.Opens.inclusion hF p.1, Circle.exp (2 * π * ((Skein.raise p).2 : ℝ)))

/-- Raised to these times the part of the surface is smoothly placed. -/
theorem contMDiff_raisedTimes :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) ∞ (raisedTimes hF) :=
  ((contMDiff_inclusion hF).comp contMDiff_fst).prodMk (contMDiff_circleExp.comp
    ((contDiff_const.mul contDiff_id).contMDiff.comp
      (contMDiff_subtype_val.comp (contMDiff_snd.comp Skein.contMDiff_raise))))

variable {N : ClosedOrientedManifold 3}
  (d : (Surface g × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)

/-- The raised part is injectively placed. -/
theorem injective_raisedTimes
    (hfi : Injective (TraceClosure.closureMap (S := StandardCollar.surface g) d ∘
      Prod.map (Subtype.val : F → Surface g) id)) : Injective (raisedTimes hF) :=
  fun _ _ h => (hfi.comp Skein.raise_injective) (congrArg (d ∘ Prod.map Subtype.val id) h)

/-- The raised part is immersed. -/
theorem injective_mfderiv_raisedTimes
    (hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (TraceClosure.closureMap
      (S := StandardCollar.surface g) d ∘ Prod.map (Subtype.val : F → Surface g) id))
    (hfo : IsOrientationPreserving
      (Skein.thickeningOrientation ((StandardCollar.orientation g).restrict F)) N.orientation
      (TraceClosure.closureMap (S := StandardCollar.surface g) d ∘
        Prod.map (Subtype.val : F → Surface g) id)) (p : F × openUnitInterval) :
    Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 1)) (raisedTimes hF) p) := by
  have h := (hfo.comp (Skein.isOrientationPreserving_raise _) (hf.mdifferentiable (by simp))
    (Skein.contMDiff_raise.mdifferentiable (by simp))).injective_mfderiv p
  rw [show (TraceClosure.closureMap (S := StandardCollar.surface g) d ∘
      Prod.map (Subtype.val : F → Surface g) id) ∘ Skein.raise =
    (d ∘ Prod.map Subtype.val id) ∘ raisedTimes hF from rfl,
    mfderiv_comp (g := d ∘ Prod.map Subtype.val id) (f := raisedTimes hF) p
      ((d.contMDiff.comp (contMDiff_subtype_val.prodMap contMDiff_id)).mdifferentiable (by simp) _)
      ((contMDiff_raisedTimes hF).mdifferentiable (by simp) _)] at h
  exact Injective.of_comp h

/-- The image in the surface of genus `g + 1` of a raised link, as a set of framed points. -/
theorem image_raisedTimes_support (hg : 0 < g) {NG : ClosedOrientedManifold 3}
    (dG : ((StandardCollar.surface (g + 1)).carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ NG.carrier)
    (V : Set (TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval))) :
    tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
        (dG ∘ Prod.map (sideEmbedding g) id ∘ raisedTimes hF) '' V =
      tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (TraceClosure.closureMap dG ∘ Skein.raise) ''
        (tangentMap ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (Prod.map (sideEmbedding g) id) ''
          (tangentMap ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
            (Prod.map (TopologicalSpace.Opens.inclusion hF) id) '' V)) := by
  have h₁ := contMDiff_thicken (I := 𝓡 2) (contMDiff_inclusion (I := 𝓡 2) (n := ∞) hF)
  have h₂ := contMDiff_thicken (I := 𝓡 2) (contMDiff_sideEmbedding hg)
  have h₃ := (TraceClosure.contMDiff_closureMap (S := StandardCollar.surface (g + 1)) dG).comp
    (Skein.contMDiff_raise (I := 𝓡 2) (F := Surface (g + 1)))
  exact ((congrArg _ (image_image_tangentMap (fun w _ => h₁.mdifferentiable (by simp) _)
      (fun w _ => h₂.mdifferentiable (by simp) _))).trans
    (image_image_tangentMap (fun w _ => (h₂.comp h₁).mdifferentiable (by simp) _)
      (fun w _ => h₃.mdifferentiable (by simp) _))).symm

/-- A link of the part of the surface, carried right of the chord and raised above the slices of two
curves, has the value of the closure of its skein stacked on the threaded curves. -/
theorem apply_closure_sideLink (hg : 0 < g)
    (hio : IsOrientationPreserving ((StandardCollar.orientation g).restrict F)
      ((StandardCollar.orientation g).restrict (puncturedOpens {base g}))
      (TopologicalSpace.Opens.inclusion hF))
    {NG : ClosedOrientedManifold 3}
    (dG : ((StandardCollar.surface (g + 1)).carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ NG.carrier)
    (hdG : IsOrientationPreserving
      ((StandardCollar.surface (g + 1)).orientation.prod TQFT.circleOrientation) NG.orientation dG)
    {a : ℂˣ} (c l : SimpleClosedCurve (𝓡 2) (Surface (g + 1)))
    (CG : FramedLink (𝓡 3) NG.carrier) (hCG : CG.numComponents = 2)
    (hb₀ : ∀ t, CG.band (Fin.cast hCG.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
      ⟨(c t, Circle.exp (2 * π * (1 / 3))), ((0 : EuclideanSpace ℝ (Fin 2)),
        TQFT.circleVelocity (Circle.exp (2 * π * (1 / 3))) 1)⟩)
    (hb₁ : ∀ t, CG.band (Fin.cast hCG.symm 1) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
      ⟨(l t, Circle.exp (2 * π * (1 / 6))), ((0 : EuclideanSpace ℝ (Fin 2)),
        TQFT.circleVelocity (Circle.exp (2 * π * (1 / 6))) 1)⟩)
    (P Q : ℂ[X]) (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval))
    {LG : FramedLink (𝓡 3) NG.carrier} (hd : Disjoint LG.image CG.image)
    (hLG : LG.support = tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
      (dG ∘ Prod.map (sideEmbedding g) id ∘ raisedTimes hF) '' L.support) :
    TraceClosure.closure (S := StandardCollar.surface (g + 1)) dG hdG ℂ a
        (SkeinAlgebra.inducedMap ℂ a (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
          (isOrientationPreserving_sideEmbedding hg) (SkeinAlgebra.inducedMap ℂ a
            (contMDiff_inclusion hF) (Set.inclusion_injective hF) hio
            (SkeinAlgebra.mk _ ℂ a L)) *
          (aeval (SkeinAlgebra.mk (StandardCollar.orientation (g + 1)) ℂ a c.flatLift) P *
            aeval (SkeinAlgebra.mk (StandardCollar.orientation (g + 1)) ℂ a l.flatLift) Q)) =
      SkeinModule.threadEach NG.orientation a (LG.union CG hd)
        (Fin.append (fun _ => X) fun i => if (i : ℕ) = 0 then P else Q) := by
  rw [SkeinAlgebra.inducedMap_mk, SkeinAlgebra.inducedMap_mk]
  refine apply_closure_mul_eq_threadEach dG hdG c l CG hCG hb₀ hb₁ P Q _ hd ?_
  exact (hLG.trans (image_raisedTimes_support hF hg dG L.support)).trans
    (congrArg _ ((FramedLink.support_map _ _ _ _).trans
      (congrArg _ (FramedLink.support_map _ _ _ _)))).symm

end Raised

/-- A skein right of the chord, stacked on the projections to the slice of a colour in a curve
isotopic to the chord and the curve across the first hole, closed round the circle, has the value
of the trace on that slice. -/
theorem finrank_mul_apply_closure_side {g : ℕ} (hg : 0 < g) {NG : ClosedOrientedManifold 3}
    [ConnectedSpace NG.carrier]
    (dG : (Surface (g + 1) × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ NG.carrier)
    (hdG : IsOrientationPreserving
      ((StandardCollar.surface (g + 1)).orientation.prod TQFT.circleOrientation) NG.orientation dG)
    {r j : ℕ} (hr : 3 ≤ r) {a : ℂˣ} (ha : IsPrimitiveRoot a (4 * r)) (hjr : j + 1 < r)
    (Φ : SkeinModule NG.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) NG.carrier) v, NG.IsPairValue (2 * r) a K v →
      v = Φ (SkeinModule.mk NG.orientation ℂ a K))
    {κ : SimpleClosedCurve (𝓡 2) (Surface (g + 1))}
    (hiso : κ.IsIsotopic (chordCurve (g + 1) g.succ_pos))
    (y : SkeinAlgebra ((StandardCollar.orientation g).restrict
      (puncturedOpens ({base g} : Finset (Surface g)))) ℂ a) :
    (Module.finrank ℂ (bhmvStateSpace ℂ a [g + 1]) : ℂ) *
        Φ (TraceClosure.closure (S := StandardCollar.surface (g + 1)) dG hdG ℂ a
          (SkeinAlgebra.inducedMap ℂ a (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
              (isOrientationPreserving_sideEmbedding hg) y *
            (aeval (SkeinAlgebra.mk (StandardCollar.orientation (g + 1)) ℂ a κ.flatLift)
                (Lagrange.basis (Finset.range (r - 1)) (loopEigen a) j) *
              aeval (SkeinAlgebra.mk (StandardCollar.orientation (g + 1)) ℂ a
                (arcCurve (g + 1) true g.succ_pos).flatLift)
                (Lagrange.basis (Finset.range (r - 1)) (loopEigen a) (j / 2))))) =
      LinearMap.trace ℂ (petalSlice a g j) ((pointedRepresentation a hg y).restrict
          fun _ hw => sideRepresentation_mem_petalSlice hg y hw) *
        Φ (SkeinModule.mk NG.orientation ℂ a (FramedLink.emptyLink _ _)) := by
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ ℂ a hiso.flatLift]
  exact TraceClosure.finrank_mul_apply_closure_basis dG hdG hr ha hjr Φ hΦ _
    fun _ hw => sideRepresentation_mem_petalSlice hg y hw

/-- Beside the straight strand of colour `j` over the base point a closed skein of the surface off
the point has the value of its trace on the slice of that colour, up to one factor. -/
theorem exists_apply_union₂_eq_trace {g : ℕ} (hg : 0 < g) {N : ClosedOrientedManifold 3}
    [ConnectedSpace N.carrier]
    (d : (Surface g × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (hd : IsOrientationPreserving ((StandardCollar.orientation g).prod TQFT.circleOrientation)
      N.orientation d)
    {r : ℕ} (hr : 3 ≤ r) {a : ℂˣ} (ha : IsPrimitiveRoot a (4 * r))
    (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v,
      N.IsPairValue (2 * r) a K v → v = Φ (SkeinModule.mk N.orientation ℂ a K))
    {F : TopologicalSpace.Opens (Surface g)}
    (hF : F ≤ puncturedOpens ({base g} : Finset (Surface g)))
    (hio : IsOrientationPreserving ((StandardCollar.orientation g).restrict F)
      ((StandardCollar.orientation g).restrict (puncturedOpens {base g}))
      (TopologicalSpace.Opens.inclusion hF))
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
    {o₂ : ManifoldOrientation I₂ M₂} {φ : M₂ → N.carrier} (hφ : ContMDiff I₂ (𝓡 3) ∞ φ)
    (hφi : Injective φ) (hφo : IsOrientationPreserving o₂ N.orientation φ)
    (hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (TraceClosure.closureMap
      (S := StandardCollar.surface g) d ∘
      Prod.map (Subtype.val : F → Surface g) (id : openUnitInterval → openUnitInterval)))
    (hfi : Injective (TraceClosure.closureMap (S := StandardCollar.surface g) d ∘
      Prod.map (Subtype.val : F → Surface g) id))
    (hfo : IsOrientationPreserving
      (Skein.thickeningOrientation ((StandardCollar.orientation g).restrict F)) N.orientation
      (TraceClosure.closureMap (S := StandardCollar.surface g) d ∘
        Prod.map (Subtype.val : F → Surface g) id))
    (hfφ : Disjoint (range (TraceClosure.closureMap (S := StandardCollar.surface g) d ∘
      Prod.map (Subtype.val : F → Surface g) id)) (range φ))
    (K : FramedLink I₂ M₂) (hK1 : K.numComponents = 1) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hK : ∀ i t, tangentMap I₂ (𝓡 3) φ (K.band i t) = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
      ⟨(base g, Circle.exp (2 * π * t)), (v, (0 : EuclideanSpace ℝ (Fin 1)))⟩) :
    ∃ μ : ℂ, ∀ j : ℕ, Even j → j ≤ r - 2 →
      ∀ x : SkeinAlgebra ((StandardCollar.orientation g).restrict F) ℂ a,
        Φ (SkeinModule.union₂ ℂ a hf hfi hfo hφ hφi hφo hfφ x
          (SkeinModule.threadEach o₂ a K fun _ => Chebyshev.S ℂ (j : ℤ))) =
        μ * LinearMap.trace ℂ (petalSlice a g j)
          ((pointedRepresentation a hg (SkeinAlgebra.inducedMap ℂ a (contMDiff_inclusion hF)
            (Set.inclusion_injective hF) hio x)).restrict
              fun _ hw => sideRepresentation_mem_petalSlice hg _ hw) := by
  have ha' : IsPrimitiveRoot (a : ℂ) (4 * r) := IsPrimitiveRoot.coe_units_iff.2 ha
  obtain ⟨NG, dG, hdG⟩ := (StandardCollar.surface (g + 1)).exists_diffeomorph_prod_circle
  have : ConnectedSpace (StandardCollar.surface (g + 1)).carrier :=
    inferInstanceAs (ConnectedSpace (Surface (g + 1)))
  have : ConnectedSpace NG.carrier :=
    dG.toHomeomorph.surjective.connectedSpace dG.contMDiff.continuous
  obtain ⟨ΦG, hΦG, -⟩ := NG.exists_pairFunctional (p := 2 * r) (a := a) (by omega)
    (by rwa [← mul_assoc])
  obtain ⟨δ, κ, hδ, hκ, hiso⟩ := exists_isPeripheralAt_sideEmbedding hg
  obtain ⟨LE, CG, hdE, hCG, -, hb₀, hb₁, -⟩ :=
    TraceClosure.exists_threadEach_eq_closure_stack dG hdG (a := a) κ
      (arcCurve (g + 1) true g.succ_pos) (FramedLink.emptyLink _ _)
  have hl : Disjoint (arcCurve (g + 1) true g.succ_pos).range (range (sideEmbedding g)) := by
    rw [range_sideEmbedding hg]
    refine disjoint_left.2 fun p hp hp' => ?_
    have h : incl p 0 = holeAbscissa 0 := ((range_arcBand_zero g.succ_pos true).subset hp).1
    have hp' : 9 / 2 < incl p 0 := hp'
    norm_num [holeAbscissa] at h
    linarith
  have hw : ∀ τ : Circle, TQFT.circleVelocity τ 1 ≠ 0 := fun τ h =>
    one_ne_zero (TQFT.circleVelocity_injective τ (h.trans (map_zero _).symm))
  obtain ⟨Λ, hΛ, hext⟩ := exists_apply_skein_eq_straight hr ha' g (StandardCollar.surface (g + 1))
    (StandardCollar.surface g) NG N (StandardSurface.isSurfaceOfType (g + 1))
    (StandardSurface.isSurfaceOfType g)
    dG d hdG hd (base g) (sideEmbedding g) (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
    (isOrientationPreserving_sideEmbedding hg) δ hδ (arcCurve (g + 1) true g.succ_pos) hl
    (isConnected_compl_arcCore g.succ_pos true) ΦG Φ hΦG hΦ (Circle.exp (2 * π * (1 / 3)))
    (Circle.exp (2 * π * (1 / 6))) (hw _) (hw _)
  refine ⟨ΦG (SkeinModule.mk NG.orientation ℂ a (FramedLink.emptyLink _ _)) /
    (Λ * (Module.finrank ℂ (bhmvStateSpace ℂ a [g + 1]) : ℂ)), fun j hje hj x => ?_⟩
  let π₀ := Lagrange.basis (Finset.range (r - 1)) (loopEigen a) j
  let q₀ := Lagrange.basis (Finset.range (r - 1)) (loopEigen a) (j / 2)
  -- the times of the link avoid those of the two slices
  let f := raisedTimes hF
  -- the value beside the slices
  let εs := contMDiff_sideEmbedding hg
  let Q : SkeinAlgebra (StandardCollar.orientation (g + 1)) ℂ a :=
    aeval (SkeinAlgebra.mk _ ℂ a κ.flatLift) π₀ *
      aeval (SkeinAlgebra.mk _ ℂ a (arcCurve (g + 1) true g.succ_pos).flatLift) q₀
  let up : SkeinAlgebra ((StandardCollar.orientation g).restrict F) ℂ a →ₗ[ℂ]
      SkeinAlgebra (StandardCollar.orientation (g + 1)) ℂ a :=
    (SkeinAlgebra.inducedMap ℂ a εs (injective_sideEmbedding hg)
      (isOrientationPreserving_sideEmbedding hg)).toLinearMap ∘ₗ
      (SkeinAlgebra.inducedMap ℂ a (contMDiff_inclusion hF)
        (Set.inclusion_injective hF) hio).toLinearMap
  let ΨG : SkeinAlgebra ((StandardCollar.orientation g).restrict F) ℂ a →ₗ[ℂ] ℂ :=
    ΦG ∘ₗ TraceClosure.closure (S := StandardCollar.surface (g + 1)) dG hdG ℂ a ∘ₗ
      LinearMap.mulRight ℂ Q ∘ₗ up
  let ΨS : SkeinAlgebra ((StandardCollar.orientation g).restrict F) ℂ a →ₗ[ℂ] ℂ :=
    Φ ∘ₗ (SkeinModule.union₂ ℂ a hf hfi hfo hφ hφi hφo hfφ).flip
      (SkeinModule.threadEach o₂ a K fun _ => Chebyshev.S ℂ (j : ℤ))
  have hCS : (K.map hφ hφi hφo.injective_mfderiv).numComponents = 1 := hK1
  have hG : ∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval))
      (LG : FramedLink (𝓡 3) NG.carrier) (hGd : Disjoint LG.image CG.image),
      LG.support = tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
        (dG ∘ Prod.map (sideEmbedding g) id ∘ f) '' L.support →
      ΨG (SkeinModule.mk _ ℂ a L) = ΦG (SkeinModule.threadEach NG.orientation a (LG.union CG hGd)
        (Fin.append (fun _ => X) fun i => if (i : ℕ) = 0 then π₀ else q₀)) := fun L LG hGd hLG =>
    congrArg ΦG (apply_closure_sideLink hF hg hio dG hdG κ _ CG hCG hb₀ hb₁ π₀ q₀ L hGd hLG)
  have hS : ∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval))
      (LS : FramedLink (𝓡 3) N.carrier)
      (hSd : Disjoint LS.image (K.map hφ hφi hφo.injective_mfderiv).image),
      LS.support = tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (d ∘ Prod.map Subtype.val id ∘ f) ''
        L.support →
      ΨS (SkeinModule.mk _ ℂ a L) = Φ (SkeinModule.threadEach N.orientation a
        (LS.union (K.map hφ hφi hφo.injective_mfderiv) hSd)
        (Fin.append (fun _ => X) fun _ => Chebyshev.S ℂ (j : ℤ))) := fun L LS hSd hLS =>
    congrArg Φ (SkeinModule.union₂_mk_eq_threadEach_raise hf hfi hfo hφ hφi hφo hfφ L K _ hLS hSd)
  have hval : ΨG x = Λ * ΨS x := hext (o := Skein.thickeningOrientation
    ((StandardCollar.orientation g).restrict F)) f (contMDiff_raisedTimes hF)
    (injective_raisedTimes hF d hfi) (injective_mfderiv_raisedTimes hF d hf hfo)
    (fun p => exp_ne_of_raise p.2) CG hCG
    (fun t => by rw [hκ t]; exact hb₀ t) hb₁ v hv _ hCS (fun t => hK _ t) j hje hj π₀ q₀
    (fun i hi => eval_basis_meridianEigenvalue ha (by omega) hj hi)
    (fun i hi => eval_basis_meridianEigenvalue ha (by omega) (by omega : j / 2 ≤ r - 2) hi)
    ΨG ΨS hG hS x
  let y := SkeinAlgebra.inducedMap ℂ a (contMDiff_inclusion hF) (Set.inclusion_injective hF) hio x
  have htr : (_ : ℂ) * ΨG x = _ :=
    finrank_mul_apply_closure_side hg dG hdG hr ha (by omega : j + 1 < r) ΦG hΦG hiso y
  have hn := finrank_bhmvStateSpace_ne_zero (g + 1) hr ha
  show ΨS x = _
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hΛ hn), mul_comm (ΦG _)]
  linear_combination htr - (Module.finrank ℂ (bhmvStateSpace ℂ a [g + 1]) : ℂ) * hval

/-- The empty skein acts on a slice as the identity. -/
theorem pointedRepresentation_one_restrict {g j : ℕ} (hg : 0 < g) {a : ℂˣ}
    {F : TopologicalSpace.Opens (Surface g)}
    (hF : F ≤ puncturedOpens ({base g} : Finset (Surface g)))
    (hio : IsOrientationPreserving ((StandardCollar.orientation g).restrict F)
      ((StandardCollar.orientation g).restrict (puncturedOpens {base g}))
      (TopologicalSpace.Opens.inclusion hF)) :
    (pointedRepresentation a hg (SkeinAlgebra.inducedMap ℂ a (contMDiff_inclusion hF)
      (Set.inclusion_injective hF) hio 1)).restrict
        (fun _ hw => sideRepresentation_mem_petalSlice (j := j) hg _ hw) =
      (1 : Module.End ℂ (petalSlice a g j)) := by
  refine LinearMap.ext fun w => Subtype.ext ?_
  show pointedRepresentation a hg _ (w : bhmvStateSpace ℂ a [g + 1]) = _
  exact LinearMap.congr_fun ((congrArg _ (map_one _)).trans (map_one _)) _

/-- Beside the straight strand of colour `j` over the base point the dimension of the state space
times the value of a closed skein of the surface off the point is its trace on the slice of that
colour times the value of the manifold. -/
theorem finrank_mul_apply_union₂_eq_trace {g : ℕ} (hg : 0 < g) {N : ClosedOrientedManifold 3}
    [ConnectedSpace N.carrier]
    (d : (Surface g × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (hd : IsOrientationPreserving ((StandardCollar.orientation g).prod TQFT.circleOrientation)
      N.orientation d)
    {r : ℕ} (hr : 3 ≤ r) {a : ℂˣ} (ha : IsPrimitiveRoot a (4 * r))
    (Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v,
      N.IsPairValue (2 * r) a K v → v = Φ (SkeinModule.mk N.orientation ℂ a K))
    {F : TopologicalSpace.Opens (Surface g)}
    (hF : F ≤ puncturedOpens ({base g} : Finset (Surface g)))
    (hio : IsOrientationPreserving ((StandardCollar.orientation g).restrict F)
      ((StandardCollar.orientation g).restrict (puncturedOpens {base g}))
      (TopologicalSpace.Opens.inclusion hF))
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
    {o₂ : ManifoldOrientation I₂ M₂} {φ : M₂ → N.carrier} (hφ : ContMDiff I₂ (𝓡 3) ∞ φ)
    (hφi : Injective φ) (hφo : IsOrientationPreserving o₂ N.orientation φ)
    (hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (TraceClosure.closureMap
      (S := StandardCollar.surface g) d ∘
      Prod.map (Subtype.val : F → Surface g) (id : openUnitInterval → openUnitInterval)))
    (hfi : Injective (TraceClosure.closureMap (S := StandardCollar.surface g) d ∘
      Prod.map (Subtype.val : F → Surface g) id))
    (hfo : IsOrientationPreserving
      (Skein.thickeningOrientation ((StandardCollar.orientation g).restrict F)) N.orientation
      (TraceClosure.closureMap (S := StandardCollar.surface g) d ∘
        Prod.map (Subtype.val : F → Surface g) id))
    (hfφ : Disjoint (range (TraceClosure.closureMap (S := StandardCollar.surface g) d ∘
      Prod.map (Subtype.val : F → Surface g) id)) (range φ))
    (K : FramedLink I₂ M₂) (hK1 : K.numComponents = 1) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hK : ∀ i t, tangentMap I₂ (𝓡 3) φ (K.band i t) = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
      ⟨(base g, Circle.exp (2 * π * t)), (v, (0 : EuclideanSpace ℝ (Fin 1)))⟩) :
    ∀ j : ℕ, Even j → j ≤ r - 2 →
      ∀ x : SkeinAlgebra ((StandardCollar.orientation g).restrict F) ℂ a,
        (Module.finrank ℂ (bhmvStateSpace ℂ a [g]) : ℂ) *
          Φ (SkeinModule.union₂ ℂ a hf hfi hfo hφ hφi hφo hfφ x
            (SkeinModule.threadEach o₂ a K fun _ => Chebyshev.S ℂ (j : ℤ))) =
        LinearMap.trace ℂ (petalSlice a g j)
          ((pointedRepresentation a hg (SkeinAlgebra.inducedMap ℂ a (contMDiff_inclusion hF)
            (Set.inclusion_injective hF) hio x)).restrict
              fun _ hw => sideRepresentation_mem_petalSlice hg _ hw) *
          Φ (SkeinModule.mk N.orientation ℂ a (FramedLink.emptyLink _ _)) := by
  obtain ⟨μ, hμ⟩ := exists_apply_union₂_eq_trace hg d hd hr ha Φ hΦ hF hio hφ hφi hφo hf hfi hfo hfφ
    K hK1 hv hK
  intro j hje hj x
  have : Module.Finite ℂ (bhmvStateSpace ℂ a [g + 1]) :=
    finite_bhmvStateSpace (orderOf_pos_iff.1 (by rw [← ha.eq_orderOf]; omega)) (fun h => by
      have := Nat.le_of_dvd (by norm_num) (ha.dvd_of_pow_eq_one 4 h)
      omega) [g + 1]
  -- the strand of colour zero beside nothing
  have h := hμ 0 Even.zero (by omega) 1
  rw [show (fun _ : Fin K.numComponents => Chebyshev.S ℂ ((0 : ℕ) : ℤ)) =
    fun _ => (1 : ℂ[X]) from funext fun _ => Chebyshev.S_zero ℂ] at h
  have h₀ := ((congrArg Φ
    (SkeinModule.union₂_empty_threadEach_one hf hfi hfo hφ hφi hφo hfφ K)).symm.trans h).trans
    (congrArg (μ * ·) ((congrArg (LinearMap.trace ℂ (petalSlice a g 0))
      (pointedRepresentation_one_restrict hg hF hio)).trans
      ((LinearMap.trace_one ℂ _).trans (congrArg Nat.cast (finrank_petalSlice_zero hr ha)))))
  rw [hμ j hje hj x, h₀]
  ring

/-- Around the point and around the sides of bands through it there are disjoint open sets. -/
theorem exists_disjoint_sides {g n : ℕ} {e : Fin n → ℝ × ℝ → Surface g}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (h0 : ∀ i, e i (0, 0) = base g) :
    ∃ W V : TopologicalSpace.Opens (Surface g), base g ∈ V ∧ Disjoint (W : Set (Surface g)) V ∧
      ∀ i, ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ t, e i (t, s) ∈ W := by
  let C : Set (Surface g) := ⋃ i, range (fun t => e i (t, 1)) ∪ range (fun t => e i (t, -1))
  have hper : ∀ i (s : ℝ), IsCompact (range fun t => e i (t, s)) := fun i s =>
    ((he i).levelCurve s).isCompact_range
  have hCc : IsCompact C := isCompact_iUnion fun i => (hper i 1).union (hper i (-1))
  have hx : base g ∉ C := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases hi with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
      exact absurd ((he i).injective_mod _ (0, 0) (ht.trans (h0 i).symm)).1 (by norm_num)
  obtain ⟨W, V, hWo, hVo, hCW, hxV, hWV⟩ := SeparatedNhds.of_isCompact_isCompact hCc
    isCompact_singleton (disjoint_singleton_right.2 hx)
  exact ⟨⟨W, hWo⟩, ⟨V, hVo⟩, hxV (Set.mem_singleton _), hWV, fun i s hs t =>
    hCW (mem_iUnion.2 ⟨i, by rcases hs with rfl | rfl <;> simp⟩)⟩

/-- The circle over a point of an open part, carried into the manifold. -/
theorem tangentMap_verticalCircle {g : ℕ} {N : ClosedOrientedManifold 3}
    (d : (Surface g × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    {V : TopologicalSpace.Opens (Surface g)} (x : V) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (i : Fin (FramedLink.verticalCircle (I := 𝓡 2) x hv).numComponents) (t : ℝ) :
    tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) (d ∘ Prod.map (Subtype.val : V → Surface g) id)
        ((FramedLink.verticalCircle (I := 𝓡 2) x hv).band i t) =
      tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
        ⟨((x : Surface g), Circle.exp (2 * π * t)), (v, (0 : EuclideanSpace ℝ (Fin 1)))⟩ := by
  rw [tangentMap_comp_at _ (d.mdifferentiable (by simp) _)
    (((contMDiff_subtype_val (n := ∞)).prodMap contMDiff_id).mdifferentiable (by simp) _)]
  refine congrArg _ ?_
  refine (SimpleClosedCurve.tangentMap_prodMap_id
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) _ _ _).trans ?_
  exact congrArg (fun D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
    (⟨((x : Surface g), Circle.exp (2 * π * t)), (D v, (0 : EuclideanSpace ℝ (Fin 1)))⟩ :
      TangentBundle ((𝓡 2).prod (𝓡 1)) (Surface g × Circle))) (mfderiv_subtype_val_eq_id V _)

/-- The pair of a band in the skeins of a part of the surface off the point has as operator the
value of the pair. -/
theorem pointedRepresentation_pair {g : ℕ} (hg : 0 < g) {a : ℂˣ} {P Q : ℂ[X]}
    {e : ℝ × ℝ → Surface g} {F : TopologicalSpace.Opens (Surface g)}
    (hF : F ≤ puncturedOpens ({base g} : Finset (Surface g)))
    (hio : IsOrientationPreserving ((StandardCollar.orientation g).restrict F)
      ((StandardCollar.orientation g).restrict (puncturedOpens {base g}))
      (TopologicalSpace.Opens.inclusion hF))
    {α β : SimpleClosedCurve (𝓡 2) F} (hα : ∀ t, (α t : Surface g) = e (t, -1))
    (hβ : ∀ t, (β t : Surface g) = e (t, 1))
    {u : Module.End ℂ (bhmvStateSpace ℂ a [g + 1])}
    (huv : HasPairValue (pointedRepresentation a hg) P Q e u) :
    pointedRepresentation a hg (SkeinAlgebra.inducedMap ℂ a (contMDiff_inclusion hF)
        (Set.inclusion_injective hF) hio (aeval (SkeinAlgebra.mk _ ℂ a β.flatLift) P *
          aeval (SkeinAlgebra.mk _ ℂ a α.flatLift) Q)) = u := by
  rw [map_mul, map_mul, ← aeval_algHom_apply, ← aeval_algHom_apply, ← aeval_algHom_apply,
    ← aeval_algHom_apply]
  let p := β.map (contMDiff_inclusion hF) (Set.inclusion_injective hF) hio.injective_mfderiv
  let q := α.map (contMDiff_inclusion hF) (Set.inclusion_injective hF) hio.injective_mfderiv
  rw [SkeinAlgebra.map_mk_flatLift ℂ a _ _ _ _ p fun _ => rfl,
    SkeinAlgebra.map_mk_flatLift ℂ a _ _ _ _ q fun _ => rfl]
  refine huv p q ?_ ?_
  · rw [SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext hβ)
  · rw [SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext hα)

/-- The product of the pairs of the bands in the skeins of a part of the surface off the point has
as operator the product of the values of the pairs. -/
theorem pointedRepresentation_pairProduct {g n : ℕ} (hg : 0 < g) {a : ℂˣ} {P Q : ℂ[X]}
    {e : Fin n → ℝ × ℝ → Surface g} {F : TopologicalSpace.Opens (Surface g)}
    (hF : F ≤ puncturedOpens ({base g} : Finset (Surface g)))
    (hio : IsOrientationPreserving ((StandardCollar.orientation g).restrict F)
      ((StandardCollar.orientation g).restrict (puncturedOpens {base g}))
      (TopologicalSpace.Opens.inclusion hF))
    (α β : Fin n → SimpleClosedCurve (𝓡 2) F) (hα : ∀ i t, (α i t : Surface g) = e i (t, -1))
    (hβ : ∀ i t, (β i t : Surface g) = e i (t, 1))
    {u : Fin n → Module.End ℂ (bhmvStateSpace ℂ a [g + 1])}
    (huv : ∀ i, HasPairValue (pointedRepresentation a hg) P Q (e i) (u i)) :
    pointedRepresentation a hg (SkeinAlgebra.inducedMap ℂ a (contMDiff_inclusion hF)
        (Set.inclusion_injective hF) hio (List.ofFn fun i : Fin n =>
          aeval (SkeinAlgebra.mk _ ℂ a (β i.rev).flatLift) P *
            aeval (SkeinAlgebra.mk _ ℂ a (α i.rev).flatLift) Q).prod) =
      (List.ofFn u).reverse.prod := by
  rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg List.prod (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, comp_apply]
  simp only [List.length_ofFn] at h₁
  refine (pointedRepresentation_pair hg hF hio (hα _) (hβ _) (huv (Fin.rev ⟨i, h₁⟩))).trans
    (congrArg u (Fin.ext ?_))
  simp only [Fin.val_rev]; omega

/-- **The trace equation**: the normalised trace of the graph knot is a power of the twist of the
colour times the trace on the slice of the product of the pairs along the bands, the first band
last, over the dimension of the state space. -/
theorem exists_normalisedTrace_eq_trace_slice {g : ℕ} (hg : 0 < g) {N : ClosedOrientedManifold 3}
    [ConnectedSpace N.carrier]
    (d : (Surface g × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
    (hd : IsOrientationPreserving ((StandardCollar.orientation g).prod TQFT.circleOrientation)
      N.orientation d)
    {n : ℕ} (e : Fin n → ℝ × ℝ → Surface g) (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hpos : ∀ i, IsOrientationPreserving Skein.Torus.planeManifoldOrientation
      (StandardCollar.orientation g) (e i))
    (h0 : ∀ i, e i (0, 0) = base g)
    (L : FramedLink ((𝓡 2).prod (𝓡 1)) (Surface g × Circle))
    (hL : IsGraphKnot (base g) ((List.ofFn fun i => loopClass (he i) (h0 i)).reverse.prod) L)
    {D : LinkDiagram} {U : Finset D.Component}
    (hD : N.IsLinkPresentedBy (L.map d.contMDiff d.injective
      fun x => (d.mfderivToContinuousLinearEquiv (by simp) x).injective) D U) :
    ∃ k : ℤ, ∀ (r j : ℕ) (a : ℂˣ), 3 ≤ r → IsPrimitiveRoot a (4 * r) → Even j → j ≤ r - 2 →
      ∀ u : Fin n → Module.End ℂ (bhmvStateSpace ℂ a [g + 1]),
        (∀ i, HasPairValue (pointedRepresentation a hg)
          (Skein.twistPolynomial a r ^ (4 * r - 1)) (Skein.twistPolynomial a r) (e i) (u i)) →
        ∀ hu : ∀ v ∈ petalSlice a g j, (List.ofFn u).reverse.prod v ∈ petalSlice a g j,
      ∀ t : ℂ, D.IsNormalisedTrace U (j + 1) (2 * r) a t →
        t = ((SkeinModule.colourTwist a (j : ℤ) ^ k : ℂˣ) : ℂ) *
          LinearMap.trace ℂ (petalSlice a g j) ((List.ofFn u).reverse.prod.restrict hu) /
            (Module.finrank ℂ (bhmvStateSpace ℂ a [g]) : ℂ) := by
  obtain ⟨W, Vo, hxV, hWV, hW⟩ := exists_disjoint_sides he h0
  let oS := StandardCollar.orientation g
  let F : TopologicalSpace.Opens (Surface g) :=
    W ⊓ puncturedOpens ({base g} : Finset (Surface g))
  have hF : F ≤ puncturedOpens ({base g} : Finset (Surface g)) := inf_le_right
  have hside : ∀ i (s : ℝ), (s = 1 ∨ s = -1) → ∀ t, e i (t, s) ∈ F := fun i s hs t => by
    refine ⟨hW i s hs t, fun h => ?_⟩
    rw [Finset.coe_singleton, mem_singleton_iff] at h
    exact disjoint_left.1 hWV (h ▸ hW i s hs t) hxV
  choose β hβ using fun i => ((he i).levelCurve 1).exists_of_forall_mem (hside i 1 (.inl rfl))
  choose α hα using fun i => ((he i).levelCurve (-1)).exists_of_forall_mem
    (hside i (-1) (.inr rfl))
  have hio : IsOrientationPreserving (oS.restrict F) (oS.restrict (puncturedOpens {base g}))
      (TopologicalSpace.Opens.inclusion hF) := fun q =>
    PreservesOrientationAt.of_comp_left (o'' := oS) (g := Subtype.val)
      (oS.isOrientationPreserving_restrict _ _) (oS.isOrientationPreserving_restrict _ q)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_inclusion hF (n := ∞)).mdifferentiableAt (by simp))
  let φ : Vo × Circle → N.carrier := d ∘ Prod.map Subtype.val id
  have hvs : ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞
      (Prod.map (Subtype.val : Vo → Surface g) (id : Circle → Circle)) :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hφ : ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ φ := d.contMDiff.comp hvs
  have hφi : Injective φ := d.injective.comp (Subtype.val_injective.prodMap injective_id)
  have hφo : IsOrientationPreserving ((oS.restrict Vo).prod TQFT.circleOrientation) N.orientation
      φ :=
    hd.comp ((oS.isOrientationPreserving_restrict _).prodMap
      (isOrientationPreserving_id TQFT.circleOrientation)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)) mdifferentiable_id)
      (d.mdifferentiable (by simp)) (hvs.mdifferentiable (by simp))
  have hws : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map (Subtype.val : F → Surface g) (id : openUnitInterval → openUnitInterval)) :=
    contMDiff_thicken contMDiff_subtype_val
  have hcl := TraceClosure.contMDiff_closureMap (S := StandardCollar.surface g) d
  have hf := hcl.comp hws
  have hfi := (TraceClosure.injective_closureMap (S := StandardCollar.surface g) d).comp
    ((Subtype.val_injective : Injective (Subtype.val : F → Surface g)).prodMap injective_id)
  have hwo : IsOrientationPreserving (Skein.thickeningOrientation (oS.restrict F))
      (Skein.thickeningOrientation oS)
      (Prod.map (Subtype.val : F → Surface g) (id : openUnitInterval → openUnitInterval)) :=
    isOrientationPreserving_thicken contMDiff_subtype_val (oS.isOrientationPreserving_restrict F)
  have hfo := (TraceClosure.isOrientationPreserving_closureMap (S := StandardCollar.surface g)
    d hd).comp hwo
      (hcl.mdifferentiable (by simp)) (hws.mdifferentiable (by simp))
  have hfφ : Disjoint (range (TraceClosure.closureMap (S := StandardCollar.surface g) d ∘
      Prod.map (Subtype.val : F → Surface g) id)) (range φ) := disjoint_left.2 <| by
    rintro _ ⟨⟨p, s⟩, rfl⟩ ⟨⟨q, z⟩, hq⟩
    have h : (q : Surface g) = p := congrArg Prod.fst (d.injective hq)
    exact disjoint_left.1 hWV p.2.1 (by rw [← h]; exact q.2)
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv : v ≠ 0 := fun h => by simpa [v] using congrArg (· 0) h
  let K : FramedLink ((𝓡 2).prod (𝓡 1)) (Vo × Circle) :=
    FramedLink.verticalCircle (⟨base g, hxV⟩ : Vo) hv
  obtain ⟨k, hk⟩ := exists_apply_bandClosure (g := g) d hd (base g) e he hpos h0 L hL hD
    (oF := oS.restrict F) contMDiff_subtype_val Subtype.val_injective
    (oS.isOrientationPreserving_restrict F) α β (fun i t => hα i t) (fun i t => hβ i t)
    hφ hφi hφo hf hfi hfo hfφ K rfl fun _ _ => rfl
  refine ⟨-k, fun r j a hr ha hje hj u huv hu t ht => ?_⟩
  have ha' : IsPrimitiveRoot (a : ℂ) (4 * r) := IsPrimitiveRoot.coe_units_iff.2 ha
  obtain ⟨Φ, hΦ, -⟩ := N.exists_pairFunctional (p := 2 * r) (a := a) (by omega)
    (by rwa [← mul_assoc])
  have : ConnectedSpace (StandardCollar.surface g).carrier :=
    inferInstanceAs (ConnectedSpace (Surface g))
  have hne := TraceClosure.apply_empty_ne_zero (S := StandardCollar.surface g) d hd (p := 2 * r)
    (by omega) (by rwa [← mul_assoc]) Φ hΦ
  have hj' := finrank_mul_apply_union₂_eq_trace hg d hd hr ha Φ hΦ hF hio hφ hφi hφo hf hfi hfo hfφ
    K rfl hv (tangentMap_verticalCircle d _ hv) j hje hj (List.ofFn fun i : Fin n =>
      aeval (SkeinAlgebra.mk (oS.restrict F) ℂ a (β i.rev).flatLift)
          (Skein.twistPolynomial a r ^ (4 * r - 1)) *
        aeval (SkeinAlgebra.mk (oS.restrict F) ℂ a (α i.rev).flatLift)
          (Skein.twistPolynomial a r)).prod
  rw [hk r a (by omega) ha' Φ hΦ j t ht] at hj'
  have hx := pointedRepresentation_pairProduct hg hF hio α β hα hβ huv
  have hres : ∀ hm, LinearMap.trace ℂ (petalSlice a g j)
      ((pointedRepresentation a hg (SkeinAlgebra.inducedMap ℂ a (contMDiff_inclusion hF)
        (Set.inclusion_injective hF) hio (List.ofFn fun i : Fin n =>
          aeval (SkeinAlgebra.mk (oS.restrict F) ℂ a (β i.rev).flatLift)
              (Skein.twistPolynomial a r ^ (4 * r - 1)) *
            aeval (SkeinAlgebra.mk (oS.restrict F) ℂ a (α i.rev).flatLift)
              (Skein.twistPolynomial a r)).prod)).restrict hm) =
      LinearMap.trace ℂ (petalSlice a g j) ((List.ofFn u).reverse.prod.restrict hu) := fun hm =>
    congrArg _ (LinearMap.ext fun w => Subtype.ext (LinearMap.congr_fun hx w))
  rw [eq_div_iff (finrank_bhmvStateSpace_ne_zero g hr ha), zpow_neg, Units.val_inv_eq_inv_val,
    ← div_eq_inv_mul, eq_div_iff (Units.ne_zero _)]
  refine mul_left_cancel₀ hne ?_
  linear_combination hj' + Φ (SkeinModule.mk N.orientation ℂ a (FramedLink.emptyLink _ _)) *
    hres fun _ hw => sideRepresentation_mem_petalSlice hg _ hw

end BandDipole

end Canon

end
