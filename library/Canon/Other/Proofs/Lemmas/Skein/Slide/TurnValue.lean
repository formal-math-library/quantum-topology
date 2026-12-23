import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreColour
import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreTube
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# Full turns of a coloured component

In an oriented three-manifold the skein threading the colour `m` along a component gains the
factor `(-1)^m A^(m² + 2m)` for each full turn of its framing, whatever is threaded along the
other components.

## Main results

* `Canon.SolidTorus.exists_outside`: the rest of a link as a link outside a tube of a component.
* `Canon.SkeinModule.threadEach_rotatedLink`
-/

noncomputable section

open Module Real Set Function Canon.SkeinModule
open Canon.Skein (IsNormalField IsAngle rotatedLink rotatedPoint triple modelVec
  contMDiff_combination)
open scoped Manifold ContDiff Topology Polynomial

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

namespace SolidTorus

/-- The points off the closed tube. -/
def outside (τ : Circle × ℂ → M) : TopologicalSpace.Opens M :=
  ⟨(closure (range τ))ᶜ, isClosed_closure.isOpen_compl⟩

omit [ChartedSpace H M] [T2Space M] in
lemma disjoint_range_outside (τ : Circle × ℂ → M) :
    Disjoint (range τ) (range (Subtype.val : outside τ → M)) := by
  rw [disjoint_left]
  rintro p hp ⟨x, rfl⟩
  exact x.2 (subset_closure hp)

/-- The components other than `i` of a link whose closed tube they avoid form a link outside. -/
theorem exists_outside (L : FramedLink I M) (i : Fin L.numComponents) {τ : Circle × ℂ → M}
    (hfar : ∀ j, j ≠ i → ∀ t, L.curve j t ∉ closure (range τ)) :
    ∃ (L₀ : FramedLink I (outside τ)) (e : Fin (1 + L₀.numComponents) ≃ Fin L.numComponents),
      e (Fin.castAdd _ 0) = i ∧ ∀ j t,
        tangentMap I I (Subtype.val : outside τ → M) (L₀.band j t) =
          L.band (e (Fin.natAdd 1 j)) t := by
  classical
  let κ := Fintype.equivFin {j : Fin L.numComponents // j ≠ i}
  let Lr : FramedLink I M :=
    ⟨Fintype.card {j : Fin L.numComponents // j ≠ i}, fun j => L.band (κ.symm j),
      ⟨fun j => L.isFramedLinkBand.smooth _, fun j => L.isFramedLinkBand.periodic _,
        fun j j' s t h =>
            ⟨κ.symm.injective (Subtype.ext (L.isFramedLinkBand.injective _ _ s t h).1),
          (L.isFramedLinkBand.injective _ _ s t h).2⟩,
        fun j => L.isFramedLinkBand.independent _⟩⟩
  have himg : Lr.image ⊆ (outside τ : Set M) := fun p hp => by
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hp
    exact hfar _ (κ.symm j).2 t
  obtain ⟨L₀, hL₀⟩ := Lr.exists_map_subtypeVal_eq _ himg
  have h := hL₀ Subtype.val_injective fun x =>
    (((outside τ).isLocalDiffeomorph_val (I := I) (n := ∞)) x).mfderivToContinuousLinearEquiv
      (by simp) |>.injective
  obtain ⟨n₀, b₀, hb₀⟩ := L₀
  simp only [Lr, FramedLink.map, FramedLink.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  let f : Fin (1 + Fintype.card {j : Fin L.numComponents // j ≠ i}) → Fin L.numComponents :=
    Fin.addCases (fun _ => i) fun j => κ.symm j
  have hf : Bijective f := by
    refine ⟨fun a b hab => ?_, fun j => ?_⟩
    · induction a using Fin.addCases with
      | left a => induction b using Fin.addCases with
        | left b => rw [Subsingleton.elim a b]
        | right b =>
          simp only [f, Fin.addCases_left, Fin.addCases_right] at hab
          exact absurd hab.symm (κ.symm b).2
      | right a => induction b using Fin.addCases with
        | left b =>
          simp only [f, Fin.addCases_left, Fin.addCases_right] at hab
          exact absurd hab (κ.symm a).2
        | right b =>
          simp only [f, Fin.addCases_right] at hab
          rw [κ.symm.injective (Subtype.ext hab)]
    · by_cases hj : j = i
      · exact ⟨Fin.castAdd _ 0, by simp [f, hj]⟩
      · exact ⟨Fin.natAdd _ (κ ⟨j, hj⟩), by simp [f]⟩
  refine ⟨⟨_, b₀, hb₀⟩, Equiv.ofBijective f hf, by simp [f], fun j t => ?_⟩
  simpa [f] using congrFun (congrFun (eq_of_heq h) j) t

/-- Threading a link in which component `i` is the image of a turned core and the others lie
outside the tube is the union of the two threaded skeins. -/
theorem threadEach_eq_union₂ {L : FramedLink I M} {i : Fin L.numComponents}
    {τ : Circle × ℂ → M} (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hτi : Injective τ)
    (hτo : IsOrientationPreserving orientation o τ) {L₀ : FramedLink I (outside τ)}
    {e : Fin (1 + L₀.numComponents) ≃ Fin L.numComponents} (he : e (Fin.castAdd _ 0) = i)
    (hrest : ∀ j t, tangentMap I I (Subtype.val : outside τ → M) (L₀.band j t) =
      L.band (e (Fin.natAdd 1 j)) t) (β : ℤ)
    (hcore : ∀ t, L.band i t =
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ ((coreLink β).band (0 : Fin 1) t))
    (P : Fin L.numComponents → R[X]) :
    threadEach o A L P = union₂ R A hτ hτi hτo contMDiff_subtype_val Subtype.val_injective
      (o.isOrientationPreserving_restrict (outside τ)) (disjoint_range_outside τ)
      (LensSpace.shellMap R A (Polynomial.aeval (shearedCurve A β (1, 0)) (P i)))
      (threadEach (o.restrict (outside τ)) A L₀ fun j => P (e (Fin.natAdd 1 j))) := by
  have hd : Disjoint ((coreLink β).map hτ hτi hτo.injective_mfderiv).image
      (L₀.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
        (o.isOrientationPreserving_restrict (outside τ)).injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact (disjoint_range_outside τ).mono (image_subset_range _ _) (image_subset_range _ _)
  rw [← threadEach_coreLink, ← threadEach_union_map (coreLink β) L₀ _ _ hτ hτi hτo
    contMDiff_subtype_val Subtype.val_injective _ (disjoint_range_outside τ) hd]
  have hb : ∀ c t, L.band (e c) t = Fin.append (m := 1) (n := L₀.numComponents)
      (fun c t => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ ((coreLink β).band c t))
      (fun c t => tangentMap I I (Subtype.val : outside τ → M) (L₀.band c t)) c t := fun c t => by
    induction c using Fin.addCases with
    | left c =>
      rw [Fin.append_left, show c = (0 : Fin 1) from Subsingleton.elim _ _, he]
      exact hcore t
    | right c => rw [Fin.append_right, hrest]
  have h := threadEach_of_band_eq (o := o) (A := A) (K' := L)
    (K := ((coreLink β).map hτ hτi hτo.injective_mfderiv).union
      (L₀.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
        (o.isOrientationPreserving_restrict (outside τ)).injective_mfderiv) hd)
    e (fun _ => false) (fun c t => hb c t)
    (Fin.append (m := 1) (n := L₀.numComponents) (fun _ => P i)
      fun j => P (e (Fin.natAdd 1 j)))
  refine Eq.trans (congrArg _ (funext fun c => ?_)) h
  have hP : ∀ c, P (e c) = Fin.append (m := 1) (n := L₀.numComponents) (fun _ => P i)
      (fun j => P (e (Fin.natAdd 1 j))) c := fun c => by
    induction c using Fin.addCases with
    | left c => rw [Fin.append_left, show c = (0 : Fin 1) from Subsingleton.elim _ _, he]
    | right c => rw [Fin.append_right]
  obtain ⟨c, rfl⟩ := e.surjective c
  exact (hP c).trans (congrArg _ (e.symm_apply_apply c).symm)

end SolidTorus

namespace SkeinModule

open SolidTorus (shearedCurve filling_shellMap)

/-- The colour `m` of a core with `β` turns is that of the untwisted core times the twist. -/
lemma shellMap_colour_turns (β m : ℤ) :
    LensSpace.shellMap R A (Polynomial.aeval (shearedCurve A β (1, 0)) (Polynomial.Chebyshev.S R m))
        =
      (((((-1 : Rˣ) ^ m) * A ^ (m * m + 2 * m)) ^ β : Rˣ) : R) • LensSpace.shellMap R A
        (Polynomial.aeval (shearedCurve A 0 (1, 0)) (Polynomial.Chebyshev.S R m)) := by
  set μ := ((-1 : Rˣ) ^ m) * A ^ (m * m + 2 * m)
  have step : ∀ γ : ℤ, LensSpace.shellMap R A
        (Polynomial.aeval (shearedCurve A (γ + 1) (1, 0)) (Polynomial.Chebyshev.S R m)) =
      (μ : R) • LensSpace.shellMap R A
        (Polynomial.aeval (shearedCurve A γ (1, 0)) (Polynomial.Chebyshev.S R m)) := fun γ => by
    have h := (filling_shellMap (R := R) (A := A) γ).twist m
    rw [show shearedCurve A γ (1, 1) = shearedCurve A (γ + 1) (1, 0) by
      simp only [shearedCurve, mul_one, zero_add, add_comm]] at h
    exact h
  induction β using Int.induction_on with
  | zero => simp
  | succ k ih => rw [step, ih, smul_smul, zpow_add_one, ← Units.val_mul, mul_comm]
  | pred k ih =>
    have h := step (-k - 1)
    rw [sub_add_cancel, ih] at h
    rw [zpow_sub_one, Units.val_mul, mul_comm, mul_smul, h, smul_smul, Units.inv_mul, one_smul]

omit [T2Space M] in
/-- The linear homotopy to a second positive field and a scaled angle keeps a normal framing. -/
lemma isSmoothFamily_turn (hE : finrank ℝ E = 3) {L : FramedLink I M} {i : Fin L.numComponents}
    {u w : ℝ → TangentBundle I M} (hu : IsNormalField L i u) (hw : IsNormalField L i w)
    (hupos : ∀ t, IsPositiveFrame (o.orient (L.band i t).proj)
      (triple hE (curveVelocity I (fun s => (L.band i s).proj) t : E) ((L.band i t).2 : E)
        ((u t).2 : E)))
    (hwpos : ∀ t, IsPositiveFrame (o.orient (L.band i t).proj)
      (triple hE (curveVelocity I (fun s => (L.band i s).proj) t : E) ((L.band i t).2 : E)
        ((w t).2 : E)))
    {θ θ' : ℝ → ℝ} {k : ℤ} (hθ : IsAngle θ k) (hθ' : IsAngle θ' k) {a : ℝ} (ha : 0 < a) :
    FramedLink.IsSmoothFamily fun j (p : ℝ × ℝ) => update L.band i (fun t =>
      (⟨(L.band i t).proj,
        (((1 - Real.smoothTransition p.1 + Real.smoothTransition p.1 * a) *
          Real.cos ((1 - Real.smoothTransition p.1) * θ t + Real.smoothTransition p.1 * θ' t)) •
            modelVec (I := I) (L.band i t).2 +
        ((1 - Real.smoothTransition p.1 + Real.smoothTransition p.1 * a) *
          Real.sin ((1 - Real.smoothTransition p.1) * θ t + Real.smoothTransition p.1 * θ' t)) •
            ((1 - Real.smoothTransition p.1) • modelVec (I := I) (u t).2 +
              Real.smoothTransition p.1 • modelVec (I := I) (w t).2) : E)⟩ :
        TangentBundle I M)) j p.2 := by
  set χ := Real.smoothTransition
  have hρ : ∀ s, 0 < 1 - χ s + χ s * a := fun s => by
    rcases (Real.smoothTransition.le_one s).eq_or_lt with h | h
    · rw [show χ s = 1 from h]; linarith
    · nlinarith [Real.smoothTransition.nonneg s, sub_pos.2 h,
        mul_nonneg (Real.smoothTransition.nonneg s) ha.le]
  have hχ : ContDiff ℝ ∞ fun p : ℝ × ℝ => χ p.1 := Real.smoothTransition.contDiff.comp contDiff_fst
  let U : ℝ × ℝ → TangentBundle I M := fun p => ⟨(u p.2).proj,
    ((1 - χ p.1) • modelVec (I := I) (u p.2).2 + χ p.1 • modelVec (I := I) (w p.2).2 : E)⟩
  have hU : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ U :=
    contMDiff_combination (hu.smooth.comp contDiff_snd.contMDiff)
      (hw.smooth.comp contDiff_snd.contMDiff) (fun p => (hw.proj p.2).trans (hu.proj p.2).symm)
      (contDiff_const.sub hχ) hχ
  let φ : ℝ × ℝ → ℝ := fun p => (1 - χ p.1) * θ p.2 + χ p.1 * θ' p.2
  have hφ : ContDiff ℝ ∞ φ := ((contDiff_const.sub hχ).mul (hθ.1.comp contDiff_snd)).add
    (hχ.mul (hθ'.1.comp contDiff_snd))
  let G : ℝ × ℝ → TangentBundle I M := fun p => ⟨(L.band i p.2).proj,
    (((1 - χ p.1 + χ p.1 * a) * Real.cos (φ p)) • modelVec (I := I) (L.band i p.2).2 +
      ((1 - χ p.1 + χ p.1 * a) * Real.sin (φ p)) • modelVec (I := I) (U p).2 : E)⟩
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ G :=
    contMDiff_combination ((L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff) hU
      (fun p => hu.proj p.2) (((contDiff_const.sub hχ).add (hχ.mul contDiff_const)).mul
        (Real.contDiff_cos.comp hφ))
      (((contDiff_const.sub hχ).add (hχ.mul contDiff_const)).mul (Real.contDiff_sin.comp hφ))
  show FramedLink.IsSmoothFamily fun j (p : ℝ × ℝ) =>
    update L.band i (fun t => G (p.1, t)) j p.2
  refine ⟨fun j => ?_, fun s => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simp only [update_self]; exact hG
    · simp only [update_of_ne hj]
      exact (L.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff
  refine Skein.isFramedLinkBand_update
    (hG.comp (f := fun t => (s, t)) (contDiff_const.prodMk contDiff_id).contMDiff) (fun t => ?_)
    (fun _ => rfl) fun t => ?_
  · show G (s, t + 1) = G (s, t)
    have hφp : φ (s, t + 1) = φ (s, t) + k * (2 * π) := by
      simp only [φ, hθ.2 t, hθ'.2 t]; ring
    simp only [G, U, hφp, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact congrArg₂ (fun (b : TangentBundle I M) (v : E) => (⟨b.proj,
      (((1 - χ s + χ s * a) * Real.cos (φ (s, t))) • modelVec (I := I) b.2 +
        ((1 - χ s + χ s * a) * Real.sin (φ (s, t))) • v : E)⟩ : TangentBundle I M))
      (L.isFramedLinkBand.periodic i t)
      (congrArg₂ (fun q r : TangentBundle I M =>
          (1 - χ s) • modelVec (I := I) q.2 + χ s • modelVec (I := I) r.2)
        (hu.periodic t) (hw.periodic t))
  · set T : E := modelVec (I := I) (curveVelocity I (fun s => (L.band i s).proj) t)
    have hpos : IsPositiveFrame (o.orient (L.band i t).proj)
        (triple hE T (modelVec (I := I) (L.band i t).2)
          ((1 - χ s) • modelVec (I := I) (u t).2 + χ s • modelVec (I := I) (w t).2)) :=
      Skein.isPositiveFrame_triple_convex hE (sub_nonneg.2 (Real.smoothTransition.le_one s))
        (Real.smoothTransition.nonneg s) (by ring) (fun _ => hupos t) fun _ => hwpos t
    have hli : LinearIndependent ℝ ![T, modelVec (I := I) (L.band i t).2,
        (1 - χ s) • modelVec (I := I) (u t).2 + χ s • modelVec (I := I) (w t).2] := by
      obtain ⟨f, -, -, hf⟩ := hpos
      classical
      refine (Skein.linearIndependent_triple_iff hE).1
        (Decidable.by_contra fun hdep => hf.ne' ?_)
      exact f.map_linearDependent _ hdep
    have h := Skein.linearIndependent_pair_combination hli (a := 0)
      (b := (1 - χ s + χ s * a) * Real.cos (φ (s, t)))
      (c := (1 - χ s + χ s * a) * Real.sin (φ (s, t))) (by
        by_contra hh
        simp only [not_or, not_not, mul_eq_zero, (hρ s).ne', false_or] at hh
        simpa [hh.1, hh.2] using Real.cos_sq_add_sin_sq (φ (s, t)))
    rwa [zero_smul, zero_add] at h

/-- **Full turns of a coloured component**: `k` full turns towards the second field of a positive
frame multiply the threaded skein by the `k`-th power of the twist of the colour. -/
theorem threadEach_rotatedLink (hE : finrank ℝ E = 3) {L : FramedLink I M}
    {i : Fin L.numComponents} {u : ℝ → TangentBundle I M} (hu : IsNormalField L i u)
    (hpos : ∀ t, IsPositiveFrame (o.orient (L.band i t).proj)
      (triple hE (curveVelocity I (fun s => (L.band i s).proj) t : E) ((L.band i t).2 : E)
        ((u t).2 : E)))
    {θ : ℝ → ℝ} {k : ℤ} (hθ : IsAngle θ k) (P : Fin L.numComponents → R[X]) {m : ℤ}
    (hP : P i = Polynomial.Chebyshev.S R m) :
    threadEach o A (rotatedLink hu hθ) P =
      (((((-1 : Rˣ) ^ m) * A ^ (m * m + 2 * m)) ^ k : Rˣ) : R) • threadEach o A L P := by
  obtain ⟨τ, a, w, ha, hτ, hτi, hτo, hfar, hw, hwpos, hτd⟩ :=
    SolidTorus.exists_coreTube hE o L i
  obtain ⟨L₀, e, he, hrest⟩ := SolidTorus.exists_outside L i hfar
  have h0 : IsAngle (fun _ => (0 : ℝ)) 0 := ⟨contDiff_const, fun t => by simp⟩
  -- deform any turned framing into a turned core
  have key : ∀ (n : ℤ) (φ : ℝ → ℝ) (hφ : IsAngle φ n), threadEach o A (rotatedLink hu hφ) P =
      union₂ R A hτ hτi hτo contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (SolidTorus.outside τ))
        (SolidTorus.disjoint_range_outside τ)
        (LensSpace.shellMap R A
          (Polynomial.aeval (shearedCurve A n (1, 0)) (Polynomial.Chebyshev.S R m)))
        (threadEach (o.restrict (SolidTorus.outside τ)) A L₀ fun j => P (e (Fin.natAdd 1 j))) :=
      fun n φ hφ => by
    have hφ' : IsAngle (fun t : ℝ => 2 * π * n * t) n :=
      ⟨contDiff_const.mul contDiff_id, fun t => by ring⟩
    have hfam := isSmoothFamily_turn (o := o) hE hu hw hpos hwpos hφ hφ' ha
    rw [← hP]
    refine Eq.trans ?_ (Eq.trans (hfam.threadEach_eq (o := o) (A := A) P 0 1)
      (SolidTorus.threadEach_eq_union₂ (L := hfam.member 1) (i := i) hτ hτi hτo he ?_ n ?_ P))
    · refine threadEach_of_band_eq (o := o) (A := A) (K := hfam.member 0)
        (K' := rotatedLink hu hφ) (Equiv.refl _) (fun _ => false)
            (fun (j : Fin L.numComponents) t => ?_) P
      show update L.band i (fun t => rotatedPoint (L.band i t) (u t) (φ t)) j t =
        update L.band i _ j t
      rcases eq_or_ne j i with rfl | hj
      · simp only [update_self, rotatedPoint, Real.smoothTransition.zero, sub_zero, zero_mul,
          add_zero, one_mul, one_smul, zero_smul]
      · simp only [update_of_ne hj]
    · intro j t
      have hne : e (Fin.natAdd 1 j) ≠ i := fun h => by
        have := congrArg Fin.val (e.injective (h.trans he.symm))
        simp at this
      refine (hrest j t).trans ?_
      show _ = update L.band i _ (e (Fin.natAdd 1 j)) t
      rw [update_of_ne hne]
    · intro t
      show update L.band i _ i t = _
      rw [update_self]
      show _ = tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (SolidTorus.coverPoint
        (SolidTorus.windingCurve 1 n 0 t) (SolidTorus.windingFraming n 0 1 t))
      have hc : SolidTorus.windingCurve 1 n 0 t = (2 * π * t, 0) := by
        simp [SolidTorus.windingCurve]
      have hv : SolidTorus.windingFraming n 0 1 t =
          (0, (⟨Real.cos (2 * π * n * t), Real.sin (2 * π * n * t)⟩ : ℂ)) := by
        refine Prod.ext rfl ?_
        show (1 : ℂ) * SolidTorus.turn n t = _
        rw [one_mul, SolidTorus.turn, show ((n : ℂ) * (2 * π) * Complex.I : ℂ) * t =
          ((2 * π * n * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
      rw [hc, hv, hτd]
      simp only [Real.smoothTransition.one, sub_self, zero_add, one_mul, zero_mul, zero_smul,
        one_smul]
  have hL : threadEach o A (rotatedLink hu h0) P = threadEach o A L P := by
    refine threadEach_of_band_eq (o := o) (A := A) (K := L) (K' := rotatedLink hu h0)
      (Equiv.refl _) (fun _ => false) (fun j t => ?_) P
    show update L.band i (fun t => rotatedPoint (L.band i t) (u t) 0) j t = L.band j t
    rcases eq_or_ne j i with rfl | hj
    · simp [rotatedPoint]
    · rw [update_of_ne hj]
  rw [← hL, key k θ hθ, key 0 _ h0, shellMap_colour_turns, map_smul, LinearMap.smul_apply]

end SkeinModule

end Canon
