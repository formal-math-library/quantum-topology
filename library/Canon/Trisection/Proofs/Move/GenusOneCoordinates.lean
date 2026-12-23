/-
Coordinates of the surface of a trisection of genus one with one one-handle.
-/
import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.TorusCurve
import Canon.Trisection.Proofs.Move.GenusOneFaces

/-!
# The surface of a trisection of genus one and type `(1; 1, 0, 0)`

Let the piece `i` of a trisection of genus one have one one-handle and the others none.  Each pair
of faces of a piece without one-handles gives a basis of the lattice of the surface whose vectors
bound discs in the two faces.  A map of the piece `i` to the circle without lift on its faces has
a degree on the surface, which vanishes on the two vectors bounding discs in these faces; so these
are equal up to sign, and suitable coordinates of the torus have one axis bounding discs in both
faces and the other in the third face.

## Main results

* `HandleCalculus.exists_torusDiffeomorph`: the diffeomorphism of a lattice automorphism.
* `HandleCalculus.IsTrisection.exists_genusOneCoordinates`: the coordinates.
-/

open Set Function Metric Topology Canon WaldhausenSphere
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- An integral power is smooth on the circle. -/
theorem contMDiff_circle_zpow (n : ℤ) : ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => z ^ n := by
  cases n with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact contMDiff_pow m
  | negSucc m =>
    simp only [zpow_negSucc]
    exact (contMDiff_pow (m + 1)).inv

/-- An automorphism of the lattice is a diffeomorphism of the torus. -/
theorem exists_torusDiffeomorph (L : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ) :
    ∃ φ : (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle),
      ∀ p, φ (torusExp p) = torusExp (latticeEquiv L p) := by
  let mon : ((ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ) → Circle × Circle → Circle × Circle := fun M z =>
    (z.1 ^ (M (1, 0)).1 * z.2 ^ (M (0, 1)).1, z.1 ^ (M (1, 0)).2 * z.2 ^ (M (0, 1)).2)
  have hmon : ∀ M p, mon M (torusExp p) = torusExp (latticeEquiv M p) := fun M p => by
    rw [show latticeEquiv M p = latticeExtend M.toLinearMap p from rfl, latticeExtend_apply]
    simp only [mon, torusExp, latticePoint, ← Circle.exp_intCast_mul, ← Circle.exp_add,
      Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine Prod.ext ?_ ?_ <;> simp only [LinearEquiv.coe_coe] <;> ring_nf
  have hsm : ∀ M, ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (mon M) := fun M =>
    (((contMDiff_circle_zpow _).comp contMDiff_fst).mul
      ((contMDiff_circle_zpow _).comp contMDiff_snd)).prodMk
    (((contMDiff_circle_zpow _).comp contMDiff_fst).mul
      ((contMDiff_circle_zpow _).comp contMDiff_snd))
  have hinv : ∀ M z, mon M.symm (mon M z) = z := fun M z => by
    obtain ⟨p, rfl⟩ := isLatticeCover_torusExp.surjective z
    rw [hmon, hmon]
    congr 1
    show latticeExtend M.symm.toLinearMap (latticeExtend M.toLinearMap p) = p
    rw [latticeExtend_comp_apply, show M.symm.toLinearMap.comp M.toLinearMap = LinearMap.id from
      LinearMap.ext M.symm_apply_apply, latticeExtend_id_apply]
  refine ⟨⟨⟨mon L, mon L.symm, hinv L, fun z => ?_⟩, hsm L, hsm L.symm⟩, hmon L⟩
  simpa using hinv L.symm z

/-- Two vectors of bases on which one degree vanishes are equal up to sign. -/
theorem eq_or_eq_neg_of_degree_eq_zero {N : ℤ × ℤ →+ ℤ} (hN : N ≠ 0)
    {L L' : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ} (h : N (L (0, 1)) = 0) (h' : N (L' (1, 0)) = 0) :
    L' (1, 0) = L (0, 1) ∨ L' (1, 0) = -L (0, 1) := by
  have hexp : ∀ v : ℤ × ℤ, N (L v) = v.1 * N (L (1, 0)) := fun v => by
    rw [show L v = v.1 • L (1, 0) + v.2 • L (0, 1) by
      rw [← map_smul, ← map_smul, ← map_add]; simp, map_add, map_zsmul, map_zsmul, h]
    simp
  have h10 : N (L (1, 0)) ≠ 0 := fun h0 => hN <| AddMonoidHom.ext fun u => by
    rw [← L.apply_symm_apply u, hexp, h0, mul_zero]; rfl
  set v := L.symm (L' (1, 0)) with hv
  have h1 : v.1 = 0 := by
    have := hexp v
    rw [hv, L.apply_symm_apply, h'] at this
    exact (mul_eq_zero.1 this.symm).resolve_right h10
  have he : L' (1, 0) = v.2 • L (0, 1) := by
    rw [← map_smul, show v.2 • ((0, 1) : ℤ × ℤ) = v by ext <;> simp [h1], hv, L.apply_symm_apply]
  have hdvd := congrArg (fun u => (L'.symm u).1) he
  simp only [map_smul, L'.symm_apply_apply, Prod.smul_fst, smul_eq_mul] at hdvd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdvd.symm with h2 | h2 <;> rw [he, h2] <;> simp

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {Φ : S × EuclideanSpace ℝ (Fin 2) → M} {P : Fin 3 → Set M} {i : Fin 3}

/-- The surface of a trisection of genus one with one one-handle in the piece `i` has coordinates
whose first axis bounds singular discs in the faces `i` and `i + 1` and whose second axis bounds
one in the face `i + 2`. -/
theorem IsTrisection.exists_genusOneCoordinates (hP : IsTrisection 1 (Pi.single i 1) P)
    (h : IsSectorTube P Φ) (o : ManifoldOrientation (𝓡 2) S) :
    ∃ ψ : (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), 𝓡 2⟯ S,
      LoopBoundsIn (P (i + 2) ∩ P i) (fun t => Φ (ψ (Circle.exp (2 * π * t), 1), 0)) ∧
      LoopBoundsIn (P i ∩ P (i + 1)) (fun t => Φ (ψ (Circle.exp (2 * π * t), 1), 0)) ∧
      LoopBoundsIn (P (i + 1) ∩ P (i + 2)) (fun t => Φ (ψ (1, Circle.exp (2 * π * t)), 0)) := by
  have hi : i + 1 + 2 = i ∧ i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 ∧ i + 1 ≠ i ∧
      i + 2 ≠ i := by clear hP; revert i; decide
  obtain ⟨Q, hQ, hQb, hQa⟩ := hP.exists_cover_discs h (c := i + 2) (Pi.single_eq_of_ne hi.2.2.2.2.2 1)
  obtain ⟨Q', hQ', hQ'a, -⟩ :=
    hP.exists_cover_discs h (c := i + 1) (Pi.single_eq_of_ne hi.2.2.2.2.1 1)
  simp only [hi.1] at hQ'a
  simp only [hi.2.2.1, hi.2.2.2.1] at hQb hQa
  -- smooth coordinates
  obtain ⟨e⟩ := isLatticeCover_torusExp.nonempty_homeomorph hQ
  let Sc : ClosedOrientedManifold 2 := { carrier := S, orientation := o }
  obtain ⟨e₁, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType Sc
    (isSurfaceOfType_circle_prod.of_homeomorph e)
  obtain ⟨e₂, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType FlatTorus.orientedTorus
    (isSurfaceOfType_circle_prod.of_homeomorph circleProdHomeomorph.symm)
  let ψ₀ : S ≃ₘ⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
    (e₁.trans e₂.symm).trans FlatTorus.torusDiffeomorph
  have hR : IsLatticeCover (ψ₀.symm.toHomeomorph ∘ torusExp) :=
    isLatticeCover_torusExp.homeomorph_comp _
  set R := ψ₀.symm.toHomeomorph ∘ torusExp
  let j : C(S, M) := ⟨fun p => Φ (p, 0), h.isClosedEmbedding_core.continuous⟩
  have hj : ∀ c p, j p ∈ P c := fun c p => h.core_mem p c
  obtain ⟨L, hL⟩ := hR.exists_matching hQ (M := M)
  obtain ⟨L', hL'⟩ := hR.exists_matching hQ' (M := M)
  have hb := hL j (s := P (i + 1) ∩ P (i + 2)) (fun p => ⟨hj _ p, hj _ p⟩) (1, 0) hQb
  have ha := hL j (s := P (i + 2) ∩ P i) (fun p => ⟨hj _ p, hj _ p⟩) (0, 1) hQa
  have ha' := hL' j (s := P i ∩ P (i + 1)) (fun p => ⟨hj _ p, hj _ p⟩) (1, 0) hQ'a
  -- the degree of the map of the piece with the one-handle
  obtain ⟨G, hG, hno⟩ := hP.exists_circleMap_no_lift (c := i) (Pi.single_eq_same i 1)
  let GS : C(S, Circle) := ⟨G ∘ j, hG.comp_continuous j.continuous (hj i)⟩
  obtain ⟨θ, N, hθ, hN⟩ := hR.exists_degree GS
  have hN0 : N ≠ 0 := fun h0 => hno <| by
    obtain ⟨l, hl⟩ := hR.exists_lift_of_degree_eq_zero hθ hN h0
    obtain ⟨θ₁, hθ₁⟩ := hP.exists_faceLift h (c := i + 2) (Pi.single_eq_of_ne hi.2.2.2.2.2 1)
      (A := P (i + 2) ∩ P i) (.inr (by rw [hi.2.2.1])) (hG.mono inter_subset_right) l.continuous hl
    obtain ⟨θ₂, hθ₂⟩ := hP.exists_faceLift h (c := i + 1) (Pi.single_eq_of_ne hi.2.2.2.2.1 1)
      (A := P i ∩ P (i + 1)) (.inl (by rw [hi.1])) (hG.mono inter_subset_left) l.continuous hl
    obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ p, θ₁ (j p) = θ₂ (j p) + n * (2 * π) := by
      obtain ⟨p₀⟩ : Nonempty S := inferInstance
      have hexp : ∀ p, Circle.exp (θ₁ (j p)) = Circle.exp (θ₂ (j p)) := fun p => by
        rw [hθ₁ _ ⟨hj _ p, hj _ p⟩, hθ₂ _ ⟨hj _ p, hj _ p⟩]
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hexp p₀)
      exact ⟨n, fun p => congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
        (g₁ := fun p => θ₁ (j p)) (g₂ := fun p => θ₂ (j p) + n * (2 * π)) (by fun_prop)
        (by fun_prop) (funext fun p => by
          simp only [comp_apply, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hexp]) p₀ hn) p⟩
    classical
    have hc := hP.isClosed_piece
    let A := P (i + 2) ∩ P i
    have hcore : ∀ x ∈ A, x ∈ P i ∩ P (i + 1) → θ₁ x = θ₂ x + n * (2 * π) := fun x hx hx' => by
      obtain ⟨p, rfl⟩ := h.faces_inter_subset i ⟨hx, hx'⟩
      exact hn p
    refine ⟨fun x => if x ∈ A then θ₁ x else θ₂ x + n * (2 * π),
      (θ₁.continuous.continuousOn.congr fun x hx => if_pos hx).union_of_isClosed
        ((θ₂.continuous.add (continuous_const (y := (n : ℝ) * (2 * π)))).continuousOn.congr
          fun x hx => ?_)
        ((hc _).inter (hc _)) ((hc _).inter (hc _)), fun x hx => ?_⟩
    · by_cases hxA : x ∈ A
      · exact (if_pos hxA).trans (hcore x hxA hx)
      · exact if_neg hxA
    · rcases hx with hx | hx
      · simp only [A, if_pos hx, hθ₁ x hx]
      · by_cases hxA : x ∈ A
        · simp only [if_pos hxA, hθ₁ x hxA]
        · simp only [if_neg hxA, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hθ₂ x hx]
  have hNa : N (L (0, 1)) = 0 :=
    IsLatticeCover.degree_eq_zero_of_loopBoundsIn (hG.mono inter_subset_right) hθ hN ha
  have hNa' : N (L' (1, 0)) = 0 :=
    IsLatticeCover.degree_eq_zero_of_loopBoundsIn (hG.mono inter_subset_left) hθ hN ha'
  have ha₂ : LoopBoundsIn (P i ∩ P (i + 1)) fun t => j (R (t • latticePoint (L (0, 1)))) := by
    rcases eq_or_eq_neg_of_degree_eq_zero hN0 hNa hNa' with e | e
    · rwa [← e]
    · rw [← neg_neg (L (0, 1)), ← e]
      exact IsLatticeCover.loopBoundsIn_neg ha'
  obtain ⟨φ, hφ⟩ := exists_torusDiffeomorph ((LinearEquiv.prodComm ℤ ℤ ℤ).trans L)
  have hhor : ∀ t : ℝ, ψ₀.symm (φ (Circle.exp (2 * π * t), 1)) =
      R (t • latticePoint (L (0, 1))) := fun t => by
    rw [show ((Circle.exp (2 * π * t), (1 : Circle))) = torusExp (t • latticePoint (1, 0)) by
      simp [torusExp, latticePoint], hφ, latticeEquiv_smul_latticePoint]
    rfl
  have hver : ∀ t : ℝ, ψ₀.symm (φ (1, Circle.exp (2 * π * t))) =
      R (t • latticePoint (L (1, 0))) := fun t => by
    rw [show (((1 : Circle), Circle.exp (2 * π * t))) = torusExp (t • latticePoint (0, 1)) by
      simp [torusExp, latticePoint], hφ, latticeEquiv_smul_latticePoint]
    rfl
  refine ⟨φ.trans ψ₀.symm, ?_, ?_, ?_⟩
  · simpa only [Diffeomorph.coe_trans, comp_apply, hhor, j, ContinuousMap.coe_mk] using ha
  · simpa only [Diffeomorph.coe_trans, comp_apply, hhor, j, ContinuousMap.coe_mk] using ha₂
  · simpa only [Diffeomorph.coe_trans, comp_apply, hver, j, ContinuousMap.coe_mk] using hb

end HandleCalculus

end
