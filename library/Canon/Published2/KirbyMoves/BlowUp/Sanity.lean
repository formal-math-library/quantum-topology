/-
Tests for blow-ups and blow-downs of framed links.
-/
import Canon.Kirby.BlowUp.Sanity
import Canon.Kirby.FennRourke.Sanity
import Canon.Knot.IntFramed.Sanity
import Canon.Published2.KirbyMoves.BlowUp

/-!
# Tests for blow-ups and blow-downs

* Blow-ups: the trivial link with one more circle of framing `±1`; the unknot with framing `a`
  comes from the empty link exactly for `a = ±1`; the Hopf link is no blow-up.  The first Kirby
  move of the library, `Kirby.IsStabilization`, is a blow-up or the inverse of one.
* Blow-downs: a blow-down undoes every blow-up; the Hopf link with framings `±1` and `a` becomes
  an unknot with framing `a ∓ 1`; two unknots become a trefoil; a trefoil cannot be removed.  The
  Fenn–Rourke move of the library is a blow-down or the inverse of one.
* Both moves are moves of isotopy classes, change the number of components by one, and keep the
  determinant of the linking matrix up to sign.
-/

namespace Published2.KirbyMoves.Sanity

open scoped Manifold ContDiff
open Metric Knot.IntFramedLink.Sanity

variable {k m n : ℕ}

/-! ### Blow-ups -/

section General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [Fact (Knot.IsSphereOrSpace (𝓡 3) M)]

/-- A blow-up adds one component. -/
theorem card_eq_of_isBlowUp {L : Knot.IntFramedLink (𝓡 3) M m} {L' : Knot.IntFramedLink (𝓡 3) M n}
    (h : IsBlowUp L L') : n = m + 1 := by
  obtain ⟨N, hN, -⟩ := h
  exact hN.card_eq

/-- The sum of the framings changes by `1` or `-1`. -/
theorem sum_framing_of_isBlowUp {L : Knot.IntFramedLink (𝓡 3) M m}
    {L' : Knot.IntFramedLink (𝓡 3) M n} (h : IsBlowUp L L') :
    ∑ i, L'.framing i = ∑ i, L.framing i + 1 ∨ ∑ i, L'.framing i = ∑ i, L.framing i - 1 := by
  obtain ⟨N, hN, hiso⟩ := h
  rw [sum_framing_eq_of_isotopic hiso]
  exact hN.sum_framing

/-- The first Kirby move of the library, in the direction that adds a component, followed by an
isotopy. -/
theorem isBlowUp_iff_isStabilization (L : Knot.IntFramedLink (𝓡 3) M m)
    (L' : Knot.IntFramedLink (𝓡 3) M n) :
    IsBlowUp L L' ↔
      m < n ∧ ∃ N : Knot.IntFramedLink (𝓡 3) M n, Kirby.IsStabilization L N ∧ N.IsotopicB L' := by
  constructor
  · rintro ⟨N, hN, hiso⟩
    exact ⟨by have := hN.card_eq; omega, N, Or.inl hN, hiso⟩
  · rintro ⟨hmn, N, hN, hiso⟩
    exact ⟨N, hN.resolve_right fun h => by have := h.card_eq; omega, hiso⟩

/-- The first Kirby move of the library is a blow-up or the inverse of a blow-up. -/
theorem isBlowUp_or_of_isStabilization {L : Knot.IntFramedLink (𝓡 3) M m}
    {L' : Knot.IntFramedLink (𝓡 3) M n} (h : Kirby.IsStabilization L L') :
    IsBlowUp L L' ∨ IsBlowUp L' L :=
  h.imp (fun h => ⟨L', h, isotopic_refl L'⟩) fun h => ⟨L, h, isotopic_refl L⟩

/-- The result of a blow-up may be moved by an isotopy. -/
theorem isBlowUp_of_isotopic_right {L : Knot.IntFramedLink (𝓡 3) M m}
    {L' : Knot.IntFramedLink (𝓡 3) M n} {L'' : Knot.IntFramedLink (𝓡 3) M k}
    (h : IsBlowUp L L') (h' : L'.IsotopicB L'') : IsBlowUp L L'' := by
  obtain rfl := card_eq_of_isotopic h'
  obtain ⟨N, hN, hiso⟩ := h
  exact ⟨N, hN, isotopic_trans hiso h'⟩

/-- A diffeomorphism isotopic to the identity moves a blow-up to a blow-up of the same links. -/
private theorem isBlowUp_of_family [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {L L₁ : Knot.IntFramedLink (𝓡 3) M m} {L' : Knot.IntFramedLink (𝓡 3) M n} (h : IsBlowUp L L')
    (σ : Equiv.Perm (Fin m)) (ε : Fin m → Bool) (hf : ∀ j, L₁.framing j = L.framing (σ j))
    (ψ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => ψ p.1 p.2)
    (hψ0 : ψ 0 = Diffeomorph.refl (𝓡 3) M ∞)
    (hψ1 : ∀ i t, ψ 1 ((L.toLink.reindex σ).reorient ε i t) = L₁.toLink i t) :
    IsBlowUp L₁ L' := by
  obtain ⟨N, hN, hiso⟩ := h
  obtain ⟨ε', hN'⟩ := (hN.reindex_left σ).reorient_left ε
  have hd (s : ℝ) (x : M) : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (ψ s) x) :=
    ((ψ s).mfderivToContinuousLinearEquiv (by simp) x).injective
  have hmap := hN'.map (ψ 1) (ψ 1).contMDiff (ψ 1).injective (hd 1)
  have hL₁ : (⟨((L.toLink.reindex σ).reorient ε).map (ψ 1) (ψ 1).contMDiff (ψ 1).injective (hd 1),
      fun j => L.framing (σ j)⟩ : Knot.IntFramedLink (𝓡 3) M m) = L₁ := by
    rw [eq_iff]
    exact ⟨Knot.Link.ext hψ1, (funext hf).symm⟩
  refine ⟨_, hL₁ ▸ hmap, isotopic_trans ?_ (isotopic_trans
    (isotopic_symm (isotopic_reorient N ε')) hiso)⟩
  have h0 : (N.toLink.reorient ε').map (ψ 0) (ψ 0).contMDiff (ψ 0).injective (hd 0) =
      N.toLink.reorient ε' := Knot.Link.ext fun i t => by
    rw [Knot.Link.map_apply, hψ0]
    rfl
  have := isotopic_of_contMDiff_family
    (F := fun s => (N.toLink.reorient ε').map (ψ s) (ψ s).contMDiff (ψ s).injective (hd s))
    (fun i => hψ.comp (contMDiff_fst.prodMk
      (((N.toLink.reorient ε').contMDiff i).comp contMDiff_snd))) N.framing 1 0
  rwa [h0] at this

end General

/-- **A blow-up is a move of isotopy classes**: in the 3-sphere the link that is blown up may be
moved by an isotopy as well. -/
theorem isBlowUp_of_isotopic_left
    {L₁ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h' : L₁.IsotopicB L) (h : IsBlowUp L L') : IsBlowUp L₁ L' := by
  obtain rfl := card_eq_of_isotopic h'
  obtain ⟨σ, ε, hiso, hf⟩ := isotopic_symm h'
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hiso.exists_diffeomorph_family_sphere
  exact isBlowUp_of_family h σ ε hf ψ hψ hψ0 hψ1

/-- The same in `ℝ³`. -/
theorem isBlowUp_of_isotopic_left_space
    {L₁ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h' : L₁.IsotopicB L) (h : IsBlowUp L L') : IsBlowUp L₁ L' := by
  obtain rfl := card_eq_of_isotopic h'
  obtain ⟨σ, ε, hiso, hf⟩ := isotopic_symm h'
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := hiso.exists_diffeomorph_family
  exact isBlowUp_of_family h σ ε hf ψ hψ hψ0 hψ1

/-- A blow-up of framed links in `ℝ³` is one in the 3-sphere. -/
theorem isBlowUp_toSphere {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : IsBlowUp L L') :
    IsBlowUp L.toSphere L'.toSphere := by
  obtain ⟨N, hN, hiso⟩ := h
  exact ⟨N.toSphere, hN.toSphere, isotopic_toSphere hiso⟩

/-- The trivial link with one more circle, of framing `1` or `-1`. -/
theorem isBlowUp_unlink (n : ℕ) (f : Fin n → ℤ) {c : ℤ} (hc : c = 1 ∨ c = -1) :
    IsBlowUp (⟨Knot.unlink n, f⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      ⟨Knot.unlink (n + 1), Fin.snoc (α := fun _ => ℤ) f c⟩ :=
  ⟨_, (Kirby.isBlowUp_unlink_iff n f _).2 ⟨fun i => by simp, by simpa using hc⟩, isotopic_refl _⟩

/-- The unknot with framing `a` is a blow-up of the empty link exactly when `a` is `1` or `-1`. -/
theorem isBlowUp_empty_unknot_iff (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0)
    (a : ℤ) :
    IsBlowUp L (⟨Knot.unknot, fun _ => a⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) ↔
      a = 1 ∨ a = -1 := by
  constructor
  · intro h
    simpa using sum_framing_of_isBlowUp h
  · exact fun h => ⟨_, (Kirby.isBlowUp_empty_unknot_iff L _).2 h, isotopic_refl _⟩

/-- The Hopf link, whatever the framings, is not a blow-up: its components are linked. -/
theorem not_isBlowUp_hopfLink (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (a b : ℤ) :
    ¬ IsBlowUp L (⟨Knot.hopfLink, ![a, b]⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) := by
  intro h
  obtain ⟨N, ⟨j, ι, -, -, -, -, hs⟩, hiso⟩ := isBlowUp_toSphere h
  obtain ⟨e, d, hd, hM⟩ := exists_linkingMatrix_apply_of_isotopic hiso
  have h01 := hM 0 1
  rw [linkingMatrix_toSphere_hopfLink, Knot.Link.linkingMatrix_apply_of_ne _ _
    (fun h => absurd (e.injective h) (by decide))] at h01
  have h0 : N.toLink.sphereLinkingNumber (e 0) (e 1) = 0 := by
    obtain hj | hj : e 0 = j ∨ e 1 = j := by
      have hne : e 0 ≠ e 1 := fun h => absurd (e.injective h) (by decide)
      omega
    · rw [hj, Knot.Link.sphereLinkingNumber_symm]
      exact hs.sphereLinkingNumber_eq_zero _
    · rw [hj]
      exact hs.sphereLinkingNumber_eq_zero _
  rw [h0] at h01
  simp at h01

/-! ### Blow-downs -/

section BlowDown

variable {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A blow-down removes one component. -/
theorem card_eq_of_isBlowDown (h : IsBlowDown L L') : m = n + 1 := by
  obtain ⟨N, hN, -⟩ := h
  exact hN.card_eq

/-- A component with framing `1` or `-1` is needed. -/
theorem exists_framing_of_isBlowDown (h : IsBlowDown L L') :
    ∃ i, L.framing i = 1 ∨ L.framing i = -1 := by
  obtain ⟨N, ⟨i, -, -, -, hi, -⟩, -⟩ := h
  exact ⟨i, hi⟩

/-- The Fenn–Rourke move of the library, in the direction that removes a component, followed by an
isotopy. -/
theorem isBlowDown_iff_isFennRourkeMove :
    IsBlowDown L L' ↔
      n < m ∧ ∃ N : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
        Kirby.IsFennRourkeMove L N ∧ N.IsotopicB L' := by
  constructor
  · rintro ⟨N, hN, hiso⟩
    exact ⟨by have := hN.card_eq; omega, N, Or.inl hN, hiso⟩
  · rintro ⟨hnm, N, hN, hiso⟩
    exact ⟨N, hN.isFennRourkeBlowDown hnm, hiso⟩

/-- The Fenn–Rourke move of the library is a blow-down or the inverse of a blow-down. -/
theorem isBlowDown_or_of_isFennRourkeMove (h : Kirby.IsFennRourkeMove L L') :
    IsBlowDown L L' ∨ IsBlowDown L' L :=
  h.imp (fun h => ⟨L', h, isotopic_refl L'⟩) fun h => ⟨L, h, isotopic_refl L⟩

/-- The half turn `(y₀, y₁, y₂, y₃) ↦ (y₀, -y₁, y₂, -y₃)` of `ℝ⁴`, the conjugation of both complex
coordinates. -/
private noncomputable def halfTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  InnerProductGeometry.coordRotation 1 3 (by decide) Real.pi

private theorem halfTurn_apply (y : EuclideanSpace ℝ (Fin 4)) :
    halfTurn y = !₂[y 0, -y 1, y 2, -y 3] := by
  ext i
  rw [halfTurn, InnerProductGeometry.coordRotation_apply]
  fin_cases i <;> simp

private theorem fullTwist_halfTurn (a : ℤ) (y : EuclideanSpace ℝ (Fin 4)) :
    Kirby.fullTwist a (halfTurn y) = halfTurn (Kirby.fullTwist a y) := by
  have harg : Real.cos (a * Complex.arg ⟨y 2, -y 3⟩) = Real.cos (a * Complex.arg ⟨y 2, y 3⟩) ∧
      Real.sin (a * Complex.arg ⟨y 2, -y 3⟩) = -Real.sin (a * Complex.arg ⟨y 2, y 3⟩) := by
    have h := Complex.arg_conj ⟨y 2, y 3⟩
    rw [show (starRingEnd ℂ) ⟨y 2, y 3⟩ = ⟨y 2, -y 3⟩ from rfl] at h
    rw [h]
    split_ifs with h'
    · rw [h', Real.sin_int_mul_pi]
      simp
    · rw [mul_neg, Real.cos_neg, Real.sin_neg]
      exact ⟨rfl, rfl⟩
  rw [halfTurn_apply, halfTurn_apply]
  ext i
  fin_cases i <;> simp [Kirby.fullTwist, harg.1, harg.2]
  ring

private theorem preserves_halfTurn : (Manifold.sphereOrientation 3).Preserves
    (Manifold.sphereOrientation 3) (Manifold.sphereEquiv halfTurn) := by
  refine (Manifold.preserves_sphereEquiv_iff 3 halfTurn).2 ?_
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h : (halfTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      ((InnerProductGeometry.coordRotation 1 3 h13 (Real.pi / 2)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).comp
      ((InnerProductGeometry.coordRotation 1 3 h13 (Real.pi / 2)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    refine LinearMap.ext fun y => ?_
    change halfTurn y = InnerProductGeometry.coordRotation 1 3 h13 (Real.pi / 2)
      (InnerProductGeometry.coordRotation 1 3 h13 (Real.pi / 2) y)
    rw [halfTurn_apply]
    ext i
    rw [InnerProductGeometry.coordRotation_apply]
    fin_cases i <;> simp [InnerProductGeometry.coordRotation_apply]
  rw [h, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

private noncomputable def halfTurnDiffeomorph :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv halfTurn
  contMDiff_toFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) halfTurn).of_le le_top
  contMDiff_invFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) halfTurn.symm).of_le le_top

/-- A blow-down after the reversal of some components. -/
private theorem exists_reorient (h : Kirby.IsFennRourkeBlowDown L L') (ε : Fin m → Bool) :
    ∃ N : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      Kirby.IsFennRourkeBlowDown (⟨L.toLink.reorient ε, L.framing⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) N ∧
      N.IsotopicB L' := by
  obtain ⟨k, ι, ψ, hι, hk, hψ, hU, hL'⟩ := h
  have hlk (i : Fin n) : (L.toLink.reorient ε).sphereLinkingNumber (ι i) k ^ 2 =
      L.toLink.sphereLinkingNumber (ι i) k ^ 2 := by
    rw [Knot.Link.sphereLinkingNumber_reorient, mul_pow, mul_pow]
    cases ε (ι i) <;> cases ε k <;> simp
  have hN : (⟨L'.toLink.reorient fun i => ε (ι i), L'.framing⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n).IsotopicB L' :=
    isotopic_symm (isotopic_reorient L' _)
  cases hε : ε k
  · refine ⟨_, ⟨k, ι, ψ, hι, hk, hψ, fun t => ?_, fun i => ⟨fun t => (hL' i).1 _, ?_⟩⟩, hN⟩
    · change (ψ (L.toLink k (Knot.Link.flip (ε k) t)) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hε]
      exact hU t
    · rw [hlk]
      exact (hL' i).2
  · have := Manifold.fact_finrank_euclideanSpace_succ 3
    have hN' : (⟨L'.toLink.reorient fun i => ε (ι i), L'.framing⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n).IsotopicB
        ⟨(L'.toLink.reorient fun i => ε (ι i)).rotate halfTurn, L'.framing⟩ :=
      isotopic_of_isotopic (Knot.Link.isotopic_rotate_coordRotation _ _ _) rfl
    refine ⟨⟨(L'.toLink.reorient fun i => ε (ι i)).rotate halfTurn, L'.framing⟩,
      ⟨k, ι, ψ.trans halfTurnDiffeomorph, hι, hk,
        hψ.diffeomorph_trans preserves_halfTurn, fun t => ?_, fun i => ⟨fun t => ?_, ?_⟩⟩,
      isotopic_trans (isotopic_symm hN') hN⟩
    · change halfTurn (ψ (L.toLink k (Knot.Link.flip (ε k) t)) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hU, hε, halfTurn_apply]
      simp [Knot.Link.flip]
    · change halfTurn (L'.toLink i _ : EuclideanSpace ℝ (Fin 4)) =
        Kirby.fullTwist (-L.framing k) (halfTurn (ψ (L.toLink (ι i) _)))
      rw [fullTwist_halfTurn, (hL' i).1]
    · rw [hlk]
      exact (hL' i).2

/-- **A blow-down is a move of isotopy classes**: the link on which it is performed may be moved by
an isotopy. -/
theorem isBlowDown_of_isotopic_left
    {L₁ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h' : L₁.IsotopicB L) (h : IsBlowDown L L') : IsBlowDown L₁ L' := by
  obtain rfl := card_eq_of_isotopic h'
  obtain ⟨σ, ε, hiso, hf⟩ := isotopic_symm h'
  obtain ⟨N, hN, hN'⟩ := h
  obtain ⟨N₁, hN₁, hN₁'⟩ := exists_reorient (hN.reindex σ (Equiv.refl _)) ε
  have hc : n < k := by have := hN.card_eq; omega
  exact ⟨N₁, (Kirby.isFennRourkeMove_of_isotopic_left (Or.inl hN₁) hc hiso.symm
    (funext hf)).isFennRourkeBlowDown hc, isotopic_trans hN₁' hN'⟩

/-- The result of a blow-down may be moved by an isotopy. -/
theorem isBlowDown_of_isotopic_right
    {L'' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : IsBlowDown L L') (h' : L'.IsotopicB L'') : IsBlowDown L L'' := by
  obtain rfl := card_eq_of_isotopic h'
  obtain ⟨N, hN, hiso⟩ := h
  exact ⟨N, hN, isotopic_trans hiso h'⟩

/-- **A blow-down undoes a blow-up.** -/
theorem isBlowDown_of_isBlowUp (h : IsBlowUp L L') : IsBlowDown L' L := by
  obtain ⟨N, hN, hiso⟩ := h
  obtain ⟨N', hN', hiso'⟩ := hN.exists_isFennRourkeMove
  exact isBlowDown_of_isotopic_left (isotopic_symm hiso)
    ⟨N', hN'.isFennRourkeBlowDown (by have := hN.card_eq; omega), hiso'⟩

/-- The absolute value of the determinant of the linking matrix is kept. -/
theorem natAbs_det_linkingMatrix_of_isBlowDown (h : IsBlowDown L L') :
    (L'.toLink.linkingMatrix L'.framing).det.natAbs =
      (L.toLink.linkingMatrix L.framing).det.natAbs := by
  obtain ⟨N, hN, hiso⟩ := h
  rw [hiso.natAbs_det_linkingMatrix_eq, Kirby.IsFennRourkeMove.natAbs_det_linkingMatrix (Or.inl hN)]

end BlowDown

/-- A circle with framing `ε = ±1` of the Hopf link is removed, and the other circle changes its
framing from `a` to `a - ε`: one strand runs through the disc, and twisting it does not knot it. -/
theorem isBlowDown_complexHopf (a : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsBlowDown (⟨Kirby.complexHopf, ![ε, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨Kirby.complexHopf.component 1, ![a - ε]⟩ :=
  ⟨_, Kirby.isFennRourkeBlowDown_complexHopf a ε hε, isotopic_refl _⟩

/-- The circle `K` with framing `ε = ±1` is removed, and its parallel that runs `k` times around it
becomes the torus knot `T(k, 1 - ε k)`, with framing `a - ε k²`. -/
theorem isBlowDown_torusKnot (k a : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    IsBlowDown (⟨(Knot.SphereTube.tube k).corePair 0, ![ε, a]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨Knot.torusKnot k (1 - ε * k) (Kirby.gcd_one_sub_mul k ε), ![a - ε * k ^ 2]⟩ :=
  ⟨_, Kirby.isFennRourkeBlowDown_corePair_tube k a ε hε, isotopic_refl _⟩

/-- **Two unknots become a trefoil**: two strands run through the disc, and the right-handed full
twist knots them. -/
theorem isBlowDown_trefoil :
    IsBlowDown (⟨(Knot.SphereTube.tube 2).corePair 0, ![-1, 0]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      ⟨Knot.torusKnot 2 3 (by decide), ![4]⟩ :=
  isBlowDown_torusKnot 2 0 (Or.inr rfl)

/-- An unknot with framing `a` can be blown down exactly when `a` is `1` or `-1`. -/
theorem isBlowDown_greatCircle_empty_iff (a : ℤ)
    (L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    IsBlowDown (⟨Knot.SphereTube.greatCircle, fun _ => a⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) L₀ ↔
      a = 1 ∨ a = -1 := by
  constructor
  · intro h
    simpa using exists_framing_of_isBlowDown h
  · exact fun h => ⟨L₀, ((Kirby.isFennRourkeMove_greatCircle_empty_iff (fun _ => a) L₀).2
      h).isFennRourkeBlowDown (by norm_num), isotopic_refl _⟩

/-- A trefoil cannot be blown down, whatever its framing. -/
theorem not_isBlowDown_trefoil (a : ℤ)
    (L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    ¬ IsBlowDown (⟨Knot.torusKnot 3 2 (by decide), fun _ => a⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) L₀ := by
  rintro ⟨N, hN, -⟩
  exact Kirby.not_isFennRourkeMove_torusKnot_three_two _ N (Or.inl hN)

end Published2.KirbyMoves.Sanity
