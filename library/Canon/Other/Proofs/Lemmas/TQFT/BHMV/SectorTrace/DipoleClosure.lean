import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandDipole
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TwistedKirbyColour
import Canon.Other.Proofs.Lemmas.Skein.Slide.ColourTwist
import Canon.Other.Proofs.Lemmas.Skein.Threading.ColourFunctional
import Canon.Other.Proofs.Lemmas.Skein.Threading.TurnedCircles
import Canon.Other.Proofs.Lemmas.Skein.Threading.UnionMapThreading
import Canon.Other.Proofs.Lemmas.Skein.Threading.VerticalStack
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Closure

/-!
# Dipoles along bands as closed skeins

The Kirby coloured circles of dipoles along bands in a surface times the circle have one turn
against the surface each. So beside any link away from them they act as the closure of the product,
band after band, of a twist and an inverse twist along the two sides of the band.

## Main results

* `Canon.BandDipole.apply_threadEach_dipoleTubes`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff Real

namespace Canon.BandDipole

open Skein (levelKirbyColour)

variable {S : ClosedOrientedManifold 2} {N : ClosedOrientedManifold 3}
  (d : (S.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)

/-- A vertical vector at a height, closed round the circle, is the vertical vector of the tube of
the band at the level of that height. -/
theorem tangentMap_closureMap_vertical {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {ι : F → S.carrier}
    (hι : ContMDiff (𝓡 2) (𝓡 2) ∞ ι) {n : ℕ} {e : Fin n → ℝ × ℝ → S.carrier} {i : Fin n}
    (hT : MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (tubes d e i)) {x : F} {t : ℝ} {c : ℂ}
    (hx : ι x = e i (t, c.re)) (h : openUnitInterval) (hh : (h : ℝ) = height n i c.im) :
    tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (TraceClosure.closureMap d ∘ Prod.map ι id)
        ((equivTangentBundleProd (𝓡 2) F 𝓘(ℝ) openUnitInterval).symm
          (⟨x, 0⟩, ⟨h, (1 / (1 + c.im ^ 2) / π / n : ℝ)⟩)) =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (tubes d e i) ⟨(t, c), ((0 : ℝ), Complex.I)⟩ := by
  set φ : ℝ → N.carrier := fun s => d (ι x, Circle.exp (2 * π * s))
  set f := TraceClosure.closureMap d ∘ Prod.map ι (id : openUnitInterval → openUnitInterval)
  have hf : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) f (x, h) :=
    ((TraceClosure.contMDiff_closureMap d).comp
      (hι.prodMap contMDiff_id)).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt 𝓘(ℝ) (𝓡 3) φ h :=
    (d.contMDiff.comp (contMDiff_const.prodMk (contMDiff_circleExp.comp
      (contDiff_const.mul contDiff_id).contMDiff))).mdifferentiableAt (by simp)
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show d (ι x, Circle.exp (2 * π * h)) = d (e i (t, c.re), Circle.exp _)
    rw [hx, hh]
  show mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) f (x, h)
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 / (1 + c.im ^ 2) / π / n : ℝ)) =
    differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (tubes d e i) (t, c) ((0 : ℝ), Complex.I)
  -- both are velocities of the vertical circle through the point
  have hv : mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) f (x, h)
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 / (1 + c.im ^ 2) / π / n : ℝ)) =
      mfderiv 𝓘(ℝ) (𝓡 3) φ h (1 / (1 + c.im ^ 2) / π / n : ℝ) := by
    rw [mfderiv_prod_eq_add_comp hf]
    have h2 : mfderiv 𝓘(ℝ) (𝓡 3) (fun z : openUnitInterval => f (x, z)) h =
        mfderiv 𝓘(ℝ) (𝓡 3) (φ ∘ Subtype.val) h := rfl
    rw [h2, mfderiv_comp h hφ (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)),
      mfderiv_opens_val]
    refine (add_apply _ _ _).trans ?_
    erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    erw [map_zero, zero_add]
    rfl
  have hl : HasDerivAt (fun s : ℝ => (t, c + s • Complex.I)) ((0 : ℝ), Complex.I) 0 :=
    (hasDerivAt_const _ _).prodMk
      ((((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add c).congr_deriv (one_smul _ _))
  have hh' : HasDerivAt (fun s : ℝ => height n i (c.im + s)) (1 / (1 + c.im ^ 2) / π / n) 0 := by
    have h := (hasDerivAt_height n i (c.im + 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add c.im)
    rw [mul_one, add_zero] at h
    exact h
  have hlin : tubes d e i ∘ (fun s : ℝ => (t, c + s • Complex.I)) =
      φ ∘ fun s : ℝ => height n i (c.im + s) := funext fun s => by
    simp [φ, tubes, hx]
  rw [hv]
  have h1 := (hT (t, c + (0 : ℝ) • Complex.I)).hasMFDerivAt.comp (0 : ℝ)
    hl.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ) (𝓡 3) φ (height n i (c.im + 0)) (mfderiv 𝓘(ℝ) (𝓡 3) φ h) := by
    rw [add_zero, ← hh]
    exact hφ.hasMFDerivAt
  have h3 := h2.comp (0 : ℝ) hh'.hasFDerivAt.hasMFDerivAt
  rw [hlin] at h1
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (tubes d e i) (t, c + (0 : ℝ) • Complex.I)
      ((1 : ℝ) • ((0 : ℝ), Complex.I)) =
      mfderiv 𝓘(ℝ) (𝓡 3) φ h ((1 : ℝ) • (1 / (1 + c.im ^ 2) / π / n : ℝ)) :=
    DFunLike.congr_fun (hasMFDerivAt_unique h1 h3) (1 : ℝ)
  have e0 : c + (0 : ℝ) • Complex.I = c := by simp
  rw [e0, one_smul, one_smul] at e1
  exact e1.symm

/-- The vector of the rim of a pole along its circle makes the turns. -/
theorem tangentMap_comp_rim {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {T : ℝ × ℂ → M}
    (hT : MDifferentiable 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T) (c : ℂ) (m t : ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T ∘ Dipole.rim c m) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T ⟨(t, c), ((0 : ℝ), unitPoint (m * t))⟩ := by
  have hs := Dipole.hasFDerivAt_squeeze_snd t
  have hu : DifferentiableAt ℝ (fun q : ℝ × ℂ => unitPoint (m * q.1)) (t, 0) :=
    (contDiff_unitPoint.differentiable (by simp) _).comp _ (differentiableAt_fst.const_mul m)
  have hr : HasFDerivAt (Dipole.rim c m) _ (t, (0 : ℂ)) :=
    hasFDerivAt_fst.prodMk ((hs.mul hu.hasFDerivAt).const_add c)
  have h := (hT _).hasMFDerivAt.comp (t, (0 : ℂ)) hr.hasMFDerivAt
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show T (t, c + squeeze 1 0 * _) = T (t, c)
    simp [squeeze_zero]
  refine (DFunLike.congr_fun h.mfderiv ((0 : ℝ), (1 : ℂ))).trans ?_
  have e0 : c + squeeze 1 (0 : ℂ) * unitPoint (m * t) = c := by simp [squeeze_zero]
  show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (t, c + squeeze 1 (0 : ℂ) * unitPoint (m * t))
      ((0 : ℝ), squeeze 1 (0 : ℂ) • fderiv ℝ (fun q : ℝ × ℂ => unitPoint (m * q.1)) (t, 0) (0, 1) +
        unitPoint (m * t) • (1 : ℂ)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (t, c) (0, unitPoint (m * t))
  rw [e0, squeeze_zero, zero_smul, zero_add, smul_eq_mul, mul_one]

/-- Equal scalars on the factors of an ordered product come out as a power. -/
private theorem prod_ofFn_smul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (c : R) :
    ∀ {n : ℕ} (f : Fin n → A),
      (List.ofFn fun i => c • f i).prod = c ^ n • (List.ofFn f).prod
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, prod_ofFn_smul c,
      smul_mul_smul_comm, ← pow_succ']

/-- The place of a circle in the order of descending levels: band after band from the last, the
second pole before the first. -/
private def descending (n : ℕ) : Fin (n * 2) ≃ Fin (n + n) :=
  finProdFinEquiv.symm.trans <| (Equiv.prodComm _ _).trans <|
    ((Equiv.prodCongr finTwoEquiv Fin.revPerm).trans (Equiv.boolProdEquivSum _)).trans <|
      (Equiv.sumComm _ _).trans finSumFinEquiv

/-- **Dipoles act as closed skeins**: beside any threaded link away from a thickened piece of the
surface that has both sides of every band, the Kirby coloured circles of the dipoles have the
value of the closure of the product of a twist at one side and an inverse twist at the other, band
after band from the last, up to nonzero factors of the colour alone. -/
theorem apply_threadEach_dipoleTubes [ConnectedSpace N.carrier]
    (hd : IsOrientationPreserving (S.orientation.prod TQFT.circleOrientation) N.orientation d)
    {r : ℕ} (hr : 2 ≤ r) {a : ℂˣ} (ha : IsPrimitiveRoot (a : ℂ) (4 * r))
    {Φ : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : ∀ (K : FramedLink (𝓡 3) N.carrier) v,
      N.IsPairValue (2 * r) a K v → v = Φ (SkeinModule.mk N.orientation ℂ a K))
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] {oF : ManifoldOrientation (𝓡 2) F} {ι : F → S.carrier}
    (hι : ContMDiff (𝓡 2) (𝓡 2) ∞ ι)
    (hfi : Injective (TraceClosure.closureMap d ∘ Prod.map ι id))
    (hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      (TraceClosure.closureMap d ∘ Prod.map ι (id : openUnitInterval → openUnitInterval)))
    (hfo : IsOrientationPreserving (Skein.thickeningOrientation oF) N.orientation
      (TraceClosure.closureMap d ∘ Prod.map ι id))
    {n : ℕ} {e : Fin n → ℝ × ℝ → S.carrier} (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hpos : ∀ i, IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation (e i))
    (α β : Fin n → SimpleClosedCurve (𝓡 2) F) (hα : ∀ i t, ι (α i t) = e i (t, -1))
    (hβ : ∀ i t, ι (β i t) = e i (t, 1))
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
    {o₂ : ManifoldOrientation I₂ M₂} {g : M₂ → N.carrier} (hg : ContMDiff I₂ (𝓡 3) ∞ g)
    (hgi : Injective g) (hgo : IsOrientationPreserving o₂ N.orientation g)
    (hfg : Disjoint (range (TraceClosure.closureMap d ∘ Prod.map ι id)) (range g))
    {κ κ' : ℂ} (hκ : ∀ m < r - 1,
      (∑ i ∈ Finset.range (r - 1), C (ProductToSum.circleWeight a (i : ℤ) *
          Skein.Slide.twistValue a i) * Chebyshev.S ℂ (i : ℤ)).eval
            (Skein.Encircling.loopEigen a m) =
        (C κ * Skein.twistPolynomial a r ^ (4 * r - 1)).eval (Skein.Encircling.loopEigen a m) ∧
      (∑ i ∈ Finset.range (r - 1), C (ProductToSum.circleWeight a (i : ℤ) *
          (Skein.Slide.twistValue a i)⁻¹) * Chebyshev.S ℂ (i : ℤ)).eval
            (Skein.Encircling.loopEigen a m) =
        (C κ' * Skein.twistPolynomial a r).eval (Skein.Encircling.loopEigen a m))
    (C₀ : FramedLink (𝓡 3) N.carrier) (ec : Fin (n + n) ≃ Fin C₀.numComponents)
    (hC : ∀ j t, C₀.band (ec j) t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      (dipoleTubes (tubes d e) j) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (K : FramedLink I₂ M₂) (P : Fin K.numComponents → ℂ[X])
    (hKC : Disjoint (K.map hg hgi hgo.injective_mfderiv).image C₀.image) :
    Φ (SkeinModule.threadEach N.orientation a ((K.map hg hgi hgo.injective_mfderiv).union C₀ hKC)
        (Fin.append P fun _ => levelKirbyColour a (2 * r))) =
      (κ * κ') ^ n * Φ (SkeinModule.union₂ ℂ a hf hfi hfo hg hgi hgo hfg
        (List.ofFn fun i : Fin n =>
          aeval (SkeinAlgebra.mk oF ℂ a (β i.rev).flatLift)
              (Skein.twistPolynomial a r ^ (4 * r - 1)) *
            aeval (SkeinAlgebra.mk oF ℂ a (α i.rev).flatLift) (Skein.twistPolynomial a r)).prod
        (SkeinModule.threadEach o₂ a K P)) := by
  have hdl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ d := d.isLocalDiffeomorph
  have hJ := isTubeSystem hdl d.injective he
  have hJpos := preservesOrientationAt_tubes hdl d.injective hd he hpos
  let T : Fin (n + n) → ℝ × ℂ → N.carrier := Fin.append (tubes d e) (tubes d e)
  let c : Fin (n + n) → ℂ := Fin.append (fun _ => Dipole.poleA) fun _ => Dipole.poleB
  let k : Fin (n + n) → ℤ := Fin.append (fun _ : Fin n => -1) fun _ : Fin n => 1
  let γ : Fin (n + n) → SimpleClosedCurve (𝓡 2) F := Fin.append α β
  let idx : Fin (n + n) → Fin n := Fin.append id id
  have hhm : ∀ (i : Fin n) (y : ℝ), height n i y ∈ Ioo (0 : ℝ) 1 := fun i y => by
    have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    exact ⟨lt_of_le_of_lt (by positivity) (height_mem i y).1,
      (height_mem i y).2.trans_le ((div_le_one hn).2 (by exact_mod_cast i.isLt))⟩
  let h₀ : Fin (n + n) → openUnitInterval := fun j =>
    ⟨height n (idx j) (c j).im, hhm _ _⟩
  let w₀ : Fin (n + n) → ℝ := fun j => 1 / (1 + (c j).im ^ 2) / π / n
  let σ := descending n
  have hw : ∀ q, 0 < w₀ (σ q) := fun q => by
    have hn : (0 : ℝ) < n := by exact_mod_cast (idx (σ q)).pos
    positivity
  have hσ : ∀ (i : Fin n) (b : Fin 2), σ (finProdFinEquiv (i, b)) =
      if b = 0 then Fin.natAdd n i.rev else Fin.castAdd n i.rev := fun i b => by
    fin_cases b <;> simp [σ, descending, finTwoEquiv]
  have hanti : StrictAnti fun q => h₀ (σ q) := fun q q' hlt => by
    obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective q
    obtain ⟨⟨i', b'⟩, rfl⟩ := finProdFinEquiv.surjective q'
    have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    show height n _ _ < height n _ _
    have hlt' : (b : ℕ) + 2 * i < b' + 2 * i' := hlt
    rcases eq_or_ne i i' with rfl | hne
    · obtain rfl : b = 0 := by omega
      obtain rfl : b' = 1 := by omega
      simp only [hσ, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false, idx, c, Fin.append_left,
        Fin.append_right, id_eq, height]
      rw [div_lt_div_iff_of_pos_right hn]
      have := Real.arctan_mono.strictMono_of_injective Real.arctan_injective
        (show Dipole.poleA.im < Dipole.poleB.im by simp [Dipole.poleA, Dipole.poleB])
      have := div_lt_div_of_pos_right this Real.pi_pos
      linarith
    · have hi : (i : ℕ) < i' := by
        rcases Nat.lt_or_ge i i' with h | h
        · exact h
        · have : (i' : ℕ) ≠ i := fun h' => hne (Fin.ext h'.symm)
          omega
      have key : ∀ (i : Fin n) (b : Fin 2), idx (σ (finProdFinEquiv (i, b))) = i.rev :=
          fun i b => by
        rw [hσ]
        fin_cases b <;> simp [idx, Fin.append_right, -Fin.natAdd_eq_addNat]
      rw [key, key]
      refine (height_mem _ _).2.trans_le (le_trans ?_ (height_mem _ _).1.le)
      rw [div_le_div_iff_of_pos_right hn]
      have hrev : ((i'.rev : Fin n) : ℕ) + 1 ≤ (i.rev : Fin n) := by
        simp only [Fin.val_rev]
        omega
      exact_mod_cast hrev
  let L₀ : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval) :=
    ⟨n * 2, fun q => (γ (σ q)).verticalBand (h₀ (σ q)) (w₀ (σ q)),
      isFramedLinkBand_verticalBand _ _ _ hw fun i j hij => .inr (hanti hij)⟩
  set L := L₀.map hf hfi hfo.injective_mfderiv with hL
  have hT : ∀ j, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T j) := fun j => by
    induction j using Fin.addCases <;> simp only [T, Fin.append_left, Fin.append_right] <;>
      exact hJ.isLocalDiffeomorph _
  have hγ : ∀ j t, ι (γ j t) = e (idx j) (t, (c j).re) := fun j t => by
    induction j using Fin.addCases <;>
      simp only [γ, idx, c, Fin.append_left, Fin.append_right, id_eq, hα, hβ] <;>
      simp [Dipole.poleA, Dipole.poleB]
  have hTi : ∀ j, T j = tubes d e (idx j) := fun j => by
    induction j using Fin.addCases <;>
      simp only [T, idx, Fin.append_left, Fin.append_right, id_eq]
  have hLb : ∀ j t, L.band (σ.symm j) t =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) ⟨(t, c j), ((0 : ℝ), Complex.I)⟩ := fun j t => by
    show tangentMap _ _ _ (L₀.band (σ.symm j) t) = _
    show tangentMap _ _ _ ((γ (σ (σ.symm j))).verticalBand (h₀ (σ (σ.symm j)))
      (w₀ (σ (σ.symm j))) t) = _
    rw [σ.apply_symm_apply, hTi]
    exact tangentMap_closureMap_vertical d hι ((hJ.isLocalDiffeomorph _).mdifferentiable (by simp))
      (hγ j t) (h₀ j) rfl
  have hdt : ∀ j, dipoleTubes (tubes d e) j = T j ∘ Dipole.rim (c j) (k j : ℝ) := fun j => by
    induction j using Fin.addCases <;>
      simp only [dipoleTubes, T, c, k, Fin.append_left, Fin.append_right, Int.cast_neg,
        Int.cast_one]
  have hCb : ∀ j t, C₀.band (ec j) t =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) ⟨(t, c j), ((0 : ℝ), unitPoint (k j * t))⟩ := fun j t => by
    rw [hC, hdt]
    exact tangentMap_comp_rim ((hT j).mdifferentiable (by simp)) _ _ _
  have hKL : Disjoint (K.map hg hgi hgo.injective_mfderiv).image L.image := by
    rw [hL, FramedLink.image_map, FramedLink.image_map]
    exact hfg.symm.mono (image_subset_range _ _) (image_subset_range _ _)
  -- the turns give the twisted colours
  have hω : levelKirbyColour a (2 * r) = ∑ i : Fin (r - 1),
      ProductToSum.circleWeight a ((i : ℕ) : ℤ) • Chebyshev.S ℂ ((i : ℕ) : ℤ) := by
    rw [Skein.levelKirbyColour_even, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => (smul_eq_C_mul _).symm
  rw [hω]
  refine (congrArg Φ (((SkeinModule.threadEach_sum_turnedCircles (n := n + n) hT
    (fun j t z => by rw [hTi]; exact hJ.periodic _ t z) (fun j q => by rw [hTi]; exact hJpos _ q)
    c k hKL hKC σ.symm ec hLb hCb
    (fun i : Fin (r - 1) => ProductToSum.circleWeight a ((i : ℕ) : ℤ))
    (fun i : Fin (r - 1) => (i : ℕ)) P).trans (SkeinModule.threadEach_union_comm _ _ _ _ _)).trans
    (SkeinModule.threadEach_union_map L₀ K _ P hf hfi hfo hg hgi hgo hfg _))).trans ?_
  -- the vertical circles are the product, each colour may be read at the loops
  set z := SkeinModule.threadEach o₂ a K P
  let Φ' : SkeinAlgebra oF ℂ a →ₗ[ℂ] ℂ :=
    Φ.comp ((SkeinModule.union₂ ℂ a hf hfi hfo hg hgi hgo hfg).flip z)
  have hord : orderOf (a ^ 4) = r := by
    rw [orderOf_pow' a (by norm_num : (4 : ℕ) ≠ 0),
      ← (IsPrimitiveRoot.coe_units_iff.1 ha).eq_orderOf,
      Nat.gcd_eq_right (dvd_mul_right 4 r), Nat.mul_div_cancel_left _ (by norm_num)]
  have hΦ' : ∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval))
      (Q : Fin L.numComponents → ℂ[X]) i, Q i = Chebyshev.S ℂ ((r : ℤ) - 1) →
      Φ' (SkeinModule.threadEach (Skein.thickeningOrientation oF) a L Q) = 0 := fun L Q i hQ => by
    have hp : 3 ≤ 2 * r := by omega
    have ha' : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by rwa [← mul_assoc]
    obtain ⟨Φ₁, hΦ₁, hzero⟩ := N.exists_pairFunctional hp ha'
    obtain rfl : Φ = Φ₁ := SkeinModule.hom_ext fun M => by
      obtain ⟨D, U, hD⟩ := N.exists_isLinkPresentedBy M
      exact (hΦ M _ ⟨⟨hp, ha'⟩, D, U, hD, rfl⟩).symm.trans (hΦ₁ M _ ⟨⟨hp, ha'⟩, D, U, hD, rfl⟩)
    show Φ (SkeinModule.union₂ ℂ a hf hfi hfo hg hgi hgo hfg _ z) = 0
    rw [← SkeinModule.threadEach_union_map L K Q P hf hfi hfo hg hgi hgo hfg
      (L.disjoint_image_map hf hfi hfo.injective_mfderiv (hfg.symm.mono_left (by
        rw [FramedLink.image_map]; exact image_subset_range _ _)))]
    exact hzero _ _ (Fin.castAdd _ i) ((Fin.append_left _ _ i).trans (by rw [hord, hQ]))
  -- the twisted colours and their values
  let Q : Fin (n + n) → ℂ[X] := fun j => ∑ i : Fin (r - 1),
    (ProductToSum.circleWeight a ((i : ℕ) : ℤ) *
      ((SkeinModule.colourTwist a ((i : ℕ) : ℤ) ^ k j : ℂˣ) : ℂ)) • Chebyshev.S ℂ ((i : ℕ) : ℤ)
  let Q' : Fin (n + n) → ℂ[X] := Fin.append (fun _ => C κ' * Skein.twistPolynomial a r)
    fun _ => C κ * Skein.twistPolynomial a r ^ (4 * r - 1)
  have hQ : ∀ j, ∀ m < r - 1, (Q j).eval (Skein.Encircling.loopEigen a m) =
      (Q' j).eval (Skein.Encircling.loopEigen a m) := fun j m hm => by
    have htw : ∀ i : ℕ, ((SkeinModule.colourTwist a (i : ℤ) : ℂˣ) : ℂ) =
        Skein.Slide.twistValue a i := fun i => by
      simp only [SkeinModule.colourTwist, Skein.Slide.twistValue, Units.val_mul,
        Units.val_neg, Units.val_one, zpow_natCast,
        show (i : ℤ) * i + 2 * i = ((i ^ 2 + 2 * i : ℕ) : ℤ) by push_cast; ring,
        Units.val_pow_eq_pow_val]
    induction j using Fin.addCases with
    | left i =>
      simp only [Q, Q', k, Fin.append_left, zpow_neg_one, Units.val_inv_eq_inv_val, htw,
        smul_eq_C_mul]
      rw [← (hκ m hm).2, Finset.sum_range]
    | right i =>
      simp only [Q, Q', k, Fin.append_right, zpow_one, htw, smul_eq_C_mul]
      rw [← (hκ m hm).1, Finset.sum_range]
  have hstack : SkeinModule.threadEach (Skein.thickeningOrientation oF) a L₀ (fun q => Q (σ q)) =
      (List.ofFn fun q => aeval (SkeinAlgebra.mk oF ℂ a (γ (σ q)).flatLift) (Q (σ q))).prod :=
    SkeinAlgebra.threadEach_verticalBand (fun q => γ (σ q)) (L := L₀) (Equiv.refl _) hanti hw
      (fun _ => rfl) fun q => Q (σ q)
  show Φ (SkeinModule.union₂ ℂ a hf hfi hfo hg hgi hgo hfg
    (SkeinModule.threadEach (Skein.thickeningOrientation oF) a L₀ fun q => Q (σ q)) z) = _
  have hcongr := SkeinAlgebra.apply_prod_congr hΦ' (IsPrimitiveRoot.coe_units_iff.1 ha)
    (by omega) (fun q => γ (σ q)) (fun q => hQ (σ q)) 1 1
  rw [one_mul, one_mul, mul_one, mul_one] at hcongr
  rw [hstack]
  refine hcongr.trans ?_
  have hprod : (List.ofFn fun q => aeval (SkeinAlgebra.mk oF ℂ a (γ (σ q)).flatLift)
      (Q' (σ q))).prod = (κ * κ') ^ n • (List.ofFn fun i : Fin n =>
        aeval (SkeinAlgebra.mk oF ℂ a (β i.rev).flatLift)
            (Skein.twistPolynomial a r ^ (4 * r - 1)) *
          aeval (SkeinAlgebra.mk oF ℂ a (α i.rev).flatLift) (Skein.twistPolynomial a r)).prod := by
    rw [← prod_ofFn_smul, List.ofFn_mul, List.prod_flatten, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    have h0 : (⟨(i : ℕ) * 2 + (0 : Fin 2), by omega⟩ : Fin (n * 2)) = finProdFinEquiv (i, 0) :=
      Fin.ext (by simp [mul_comm])
    have h1 : (⟨(i : ℕ) * 2 + (1 : Fin 2), by omega⟩ : Fin (n * 2)) = finProdFinEquiv (i, 1) :=
      Fin.ext (by simp [mul_comm, add_comm])
    simp only [comp_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    erw [h0, h1]
    rw [hσ, hσ, if_pos rfl, if_neg (by decide)]
    simp only [γ, Q', Fin.append_left, Fin.append_right, map_mul, aeval_C, ← Algebra.smul_def,
      smul_mul_smul_comm]
  rw [hprod]
  show Φ (SkeinModule.union₂ ℂ a hf hfi hfo hg hgi hgo hfg _ z) = _
  exact ((congrArg Φ (LinearMap.map_smul₂ _ _ _ _)).trans (map_smul Φ _ _)).trans
    (smul_eq_mul _ _)

end Canon.BandDipole

end
