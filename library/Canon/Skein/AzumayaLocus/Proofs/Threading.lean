/-
Chebyshev–Frobenius homomorphisms under isomorphisms of skein algebras.
-/
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Lemmas.Links2.Proofs.Skein.ParallelCopies
import Canon.Lemmas.Links3.Proofs.Skein.Thickening
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.ThreadIsotopy
import Canon.Skein.AzumayaLocus.Proofs.CentreLifts
import Canon.Skein.ChebyshevFrobeniusB

/-!
# Chebyshev–Frobenius homomorphisms under isomorphisms of skein algebras

Diffeomorphisms of surfaces, and the isomorphism between the skein algebra of curves with vector
fields and that of bands, carry homomorphisms that thread a Chebyshev polynomial to such ones.

## Main results

* `Skein.IsChebyshevFrobenius.arrowCongr_mapAlgEquiv`: diffeomorphisms.
* `Skein.OtherBridge.isChebyshevFrobenius_of_isThreading`: from curves with vector fields to bands.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {R : Type*} [CommRing R] {ε ζ : Rˣ} {N : ℕ}

/-- A diffeomorphism carries Chebyshev–Frobenius homomorphisms to Chebyshev–Frobenius
homomorphisms. -/
theorem IsChebyshevFrobenius.arrowCongr_mapAlgEquiv {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']
    [IsManifold I' ∞ F'] [T2Space F'] {o : Manifold.Orientation I F}
    {o' : Manifold.Orientation I' F'} (Φ : F ≃ₘ^∞⟮I, I'⟯ F') (hΦ : o.Preserves o' Φ)
    {Ch : SkeinAlgebra o' R ε →ₐ[R] SkeinAlgebra o' R ζ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) :
    IsChebyshevFrobenius N ((SkeinAlgebra.mapAlgEquiv Φ hΦ).symm.arrowCongr
      (SkeinAlgebra.mapAlgEquiv Φ hΦ).symm Ch).toLinearMap := by
  intro n b L hb hL
  have hj : ContMDiff (I.prod 𝓘(ℝ)) (I'.prod 𝓘(ℝ)) ∞ (Prod.map Φ (id : ℝ → ℝ)) :=
    contMDiff_prodMap_id Φ.contMDiff
  have hji := Φ.injective.prodMap (Function.injective_id (α := ℝ))
  have hjo := preserves_prodMap_id_of_contMDiff Φ.contMDiff hΦ
  apply (SkeinAlgebra.mapAlgEquiv (R := R) (A := ζ) Φ hΦ).injective
  refine ((SkeinAlgebra.mapAlgEquiv (R := R) (A := ζ) Φ hΦ).apply_symm_apply _).trans ?_
  show Ch (SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') R ε
    (Prod.map Φ id) _) =
      SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') R ζ (Prod.map Φ id) _
  rw [thread, SkeinModule.map_thread_comp hj hji hjo _ hb, SkeinModule.map_mk hj hji hjo]
  exact hCh n _ (L.map _) (hb.comp_of_preserves hj hji hjo)
    (by rw [FramedLink.coe_map hj hji hjo, hL, bandSet_comp])

open Published3.Links Published2.Links.Skein in
/-- A homomorphism that threads the `N`-th Chebyshev polynomial through links given by curves with
vector fields is a Chebyshev–Frobenius homomorphism for links given by bands. -/
theorem OtherBridge.isChebyshevFrobenius_of_isThreading [SecondCountableTopology F]
    [BoundarylessManifold I F] (o : Manifold.Orientation I F) (hE : Module.finrank ℝ E = 2)
    {Ch : Canon.SkeinAlgebra o.toOther R ε →ₐ[R] Canon.SkeinAlgebra o.toOther R ζ}
    (hCh : ∀ L, Canon.SkeinModule.IsThreading (Canon.Skein.thickeningOrientation o.toOther) ζ
      (Polynomial.Chebyshev.C R N) L (Ch (Canon.SkeinAlgebra.mk o.toOther R ε L))) :
    IsChebyshevFrobenius N ((skeinAlgebraEquiv R ε o hE).arrowCongr
      (skeinAlgebraEquiv R ζ o hE) Ch).toLinearMap := by
  intro n b L hb hL
  have he (c) : Canon.IsSmoothBand (I.prod 𝓘(ℝ)) (b c) 1 :=
    ⟨one_pos, hb.1 c, fun s t => hb.2.1 c t s,
      fun t t' s s' hs hs' h => (hb.2.2.2.1 c c t s t' s' hs hs' h).2,
      fun t s hs => hb.2.2.1 c t s hs⟩
  have hd (c c' t t' s s') (hs : |s| ≤ 1) (hs' : |s'| ≤ 1) (h : b c (t, s) = b c' (t', s')) :
      c = c' := (hb.2.2.2.1 c c' t s t' s' hs hs' h).1
  -- the cores of the bands, and parallel copies of them at different heights
  let K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ) := ⟨n, _,
    Canon.isFramedLinkBand_bandLongitude he hd (κ := id) (x := fun _ => 0) (fun _ _ h _ => h)
      (by simp)⟩
  let x (m : ℕ) (j : Fin m) : ℝ := ((j : ℝ) + 2)⁻¹
  have hx {m : ℕ} (i j : Fin m) (h : x m i = x m j) : i = j := by
    simpa [x, Fin.ext_iff] using h
  have hx1 {m : ℕ} (j : Fin m) : |x m j| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by linarith [j.val.cast_nonneg (α := ℝ)])
  let C (k : Fin n → ℕ) : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ) := ⟨∑ c, k c, _,
    Canon.isFramedLinkBand_bandLongitude he hd (κ := fun j => (finSigmaFinEquiv.symm j).1)
      (x := x _) (fun i j _ h => hx i j h) hx1⟩
  have hC (k : Fin n → ℕ) : K.IsParallelCopies k (C k) := ⟨b, 1, he, hd, fun _ _ => rfl,
    finSigmaFinEquiv.symm, x _, fun i j _ h => hx i j h, hx1, fun _ _ => rfl⟩
  have hCl (k : Fin n → ℕ) : linkClass (C k) = Quotient.mk _ (cable (I.prod 𝓘(ℝ)) b k) := by
    simpa using linkClass_eq_cable one_pos he hd
      (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) k (C k) finSigmaFinEquiv.symm (x _)
      (fun i j _ h => hx i j h) hx1 fun _ _ => rfl
  have hK : linkClass K = Quotient.mk _ L :=
    IsThickening.linkClass_eq ⟨b, hb, hL, fun i t => ⟨1, one_pos, rfl⟩⟩
  -- links of `F × ℝ` in the thickening by the unit interval
  let sh (K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)) :=
    K.map contMDiff_toThickening toThickening_injective
      (isOrientationPreserving_toThickening o).injective_mfderiv
  have hsh (A : Rˣ) {K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)}
      {U : FramedLink (I.prod 𝓘(ℝ)) (F × ℝ)} (h : linkClass K = Quotient.mk _ U) :
      skeinAlgebraEquiv R A o hE (Canon.SkeinAlgebra.mk o.toOther R A (sh K)) =
        SkeinModule.mk (thickenedOrientation o) R A U :=
    skeinAlgebraEquiv_mk R A o hE _ _ ((thickeningClass_map_toThickening o K).trans h)
  have key := (hCh (sh K)).unique
    (Canon.SkeinModule.IsThreading.map (o' := Canon.Skein.thickeningOrientation o.toOther)
      (⟨C, hC, rfl⟩ : Canon.SkeinModule.IsThreading (thickenedOrientation o).toOther ζ
        (Polynomial.Chebyshev.C R N) K _)
      contMDiff_toThickening toThickening_injective (isOrientationPreserving_toThickening o))
  let G : Canon.SkeinModule (thickenedOrientation o).toOther R ζ →ₗ[R]
      SkeinModule (thickenedOrientation o) R ζ :=
    (skeinAlgebraEquiv R ζ o hE).toLinearMap ∘ₗ (Canon.SkeinModule.map R ζ
      contMDiff_toThickening toThickening_injective (isOrientationPreserving_toThickening o))
  show skeinAlgebraEquiv R ζ o hE (Ch ((skeinAlgebraEquiv R ε o hE).symm _)) = _
  rw [← hsh ε hK, AlgEquiv.symm_apply_apply, key]
  exact (map_sum G _ _).trans (Finset.sum_congr rfl fun i _ =>
    (map_smul G _ _).trans (congrArg _ ((congrArg (skeinAlgebraEquiv R ζ o hE)
      (Canon.SkeinModule.map_mk ..)).trans (hsh ζ (hCl i)))))

end Skein
