/-
The open book of a surgery on a framed closed pure braid.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.FramedQuotient

/-!
# The open book of a surgery

Surgery on the closure of a pure braid word with any framings gives a manifold with an open book:
the page is the disc with one hole for each strand, the monodromy is the braid followed by the
framings, and the page times the interval reverses the orientation.

## Main definitions

* `ReshetikhinTuraev.BookValue.IsBookMap n φ Φ`: the map `Φ` presents a space as the open book
  with the monodromy `φ`.
* `ReshetikhinTuraev.BookValue.slab`: the coordinates of the page and the time.

## Main results

* `ReshetikhinTuraev.BookValue.exists_isBookMap`: the open book of a surgery.
* `ReshetikhinTuraev.BookValue.exists_isSurgery_isBookMap`: every framed closed pure braid has a
  surgery with an open book.
-/

open scoped Manifold ContDiff Topology
open Complex (I)
open Filter Set Braid Braid.ClosedBraid DefectTQFT.SurgeryHQFT.OpenBook
open Metric (sphere)

noncomputable section

namespace ReshetikhinTuraev.BookValue

/-- **The open book**: `Φ` maps the page with `n` holes times the interval onto the space, takes
the intervals over the boundary of the page to points and glues the time `1` to the time `0` by
`φ`, and identifies nothing else. -/
structure IsBookMap {M : Type*} [TopologicalSpace M] (n : ℕ) (φ : ℂ → ℂ) (Φ : ℂ × ℝ → M) :
    Prop where
  continuousOn : ContinuousOn Φ (page n ×ˢ Icc (0 : ℝ) 1)
  exists_eq : ∀ y, ∃ x ∈ page n ×ˢ Icc (0 : ℝ) 1, Φ x = y
  eq_iff : ∀ {x y}, x ∈ page n ×ˢ Icc (0 : ℝ) 1 → y ∈ page n ×ˢ Icc (0 : ℝ) 1 →
    (Φ x = Φ y ↔ x = y ∨ (x.1 = y.1 ∧ x.1 ∉ pageInterior n) ∨ (x.2 = 1 ∧ y = (φ x.1, 0)) ∨
      (y.2 = 1 ∧ x = (φ y.1, 0)))

/-- The point of the page and the time with given coordinates. -/
def slab (y : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (⟨y 0, y 1⟩, y 2)

theorem continuous_slab : Continuous slab :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The open book in space reverses the coordinates of the page and the time. -/
theorem contDiffAt_seamBook_slab {y : EuclideanSpace ℝ (Fin 3)} (hy : (slab y).1 ∈ pageInterior n) :
    ContDiffAt ℝ ∞ (fun y => seamBook w (-(slab y).2, (slab y).1)) y ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.Orientation.euclidean 3)
        (fun y => seamBook w (-(slab y).2, (slab y).1)) y := by
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ := (-(EuclideanSpace.proj (2 : Fin 3))).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3)))) with hA
  have e : ∀ z, (-(slab z).2, (slab z).1) = A z := fun z =>
    Prod.ext (by simp [A, slab]) (Complex.ext (by simp [A, slab]) (by simp [A, slab]))
  simp only [e]
  have hS : ContDiffAt ℝ ∞ (seamBook w) (A y) := contDiffAt_seamBook (by rw [← e]; exact hy)
  refine ⟨hS.comp y A.contDiff.contDiffAt, ?_⟩
  refine Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg ?_
  set S := fderiv ℝ (seamBook w) (A y)
  have hD : fderiv ℝ (fun y => seamBook w (A y)) y = S.comp A :=
    (HasFDerivAt.comp y (hS.differentiableAt (by simp)).hasFDerivAt A.hasFDerivAt).fderiv
  have hdet := det_seamBook_pos (w := w) (x := A y) (by rw [← e]; exact hy)
  have h0 : A (EuclideanSpace.single 0 1) = Manifold3.realComplexBasis 1 := by
    rw [Manifold3.realComplexBasis_one]
    exact Prod.ext (by simp [A]) (Complex.ext (by simp [A]) (by simp [A]))
  have h1 : A (EuclideanSpace.single 1 1) = Manifold3.realComplexBasis 2 := by
    rw [Manifold3.realComplexBasis_two]
    exact Prod.ext (by simp [A]) (Complex.ext (by simp [A]) (by simp [A]))
  have h2 : A (EuclideanSpace.single 2 1) = -Manifold3.realComplexBasis 0 := by
    rw [Manifold3.realComplexBasis_zero]
    exact Prod.ext (by simp [A]) (Complex.ext (by simp [A]) (by simp [A]))
  simp only [hD, ContinuousLinearMap.comp_apply]
  rw [Module.Basis.det_apply, Matrix.det_fin_three] at hdet ⊢
  simp only [Module.Basis.toMatrix_apply, h0, h1, h2, map_neg, Finsupp.neg_apply] at hdet ⊢
  linarith

/-- No strand of a braid word crosses itself. -/
theorem crossing_self (a : Fin n) : crossing w a a = 0 := by
  suffices h : ∀ p : Equiv.Perm (Fin n), crossingAux w p a a = 0 from h 1
  induction w with
  | nil => exact fun _ => rfl
  | cons l w ih =>
    intro p
    rw [crossingAux, ih, add_zero, if_neg]
    rintro (⟨e₁, e₂⟩ | ⟨e₁, e₂⟩) <;> simpa using congrArg Fin.val (p.injective (e₁.symm.trans e₂))

/-- The components of a closed pure braid have the blackboard framing `0`. -/
theorem linkingMatrix_self (hw : strandPerm w = 1) (a : Fin n) :
    linkingMatrix w (Component.mk w a) (Component.mk w a) = 0 := by
  have h : ∀ b, Component.mk w b = Component.mk w a → b = a := fun b e => by
    have := Quotient.exact (s := Equiv.Perm.SameCycle.setoid (strandPerm w)) e
    change (strandPerm w).SameCycle b a at this
    rwa [hw, Equiv.Perm.sameCycle_one] at this
  rw [linkingMatrix, Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_, Int.zero_ediv]
  split_ifs with e
  · rw [h b e.1, h c e.2, crossing_self]
  · rfl

theorem radialShrink_mul {u : ℂ} (hu : ‖u‖ = 1) (s : ℝ) (z : ℂ) :
    Knot.radialShrink s (u * z) = u * Knot.radialShrink s z := by
  rw [Knot.radialShrink, Knot.radialShrink, map_mul, Complex.normSq_eq_norm_sq u, hu, one_pow,
    one_mul, mul_smul_comm]

section Surgery

variable {m : ℕ} {f : Fin m → Fin n} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M}

/-- **The open book of a surgery** on a closed pure braid with any framings; away from the holes
and the outer circle it is smooth and reverses the orientation of the page times the interval. -/
theorem exists_isBookMap (hL : IsClosedBraidFrom w f L) (hw : strandPerm w = 1)
    {A : Knot.Tube L.toSphere} {σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hσ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) A 0 1 o σ) {κ : Fin n → ℤ}
    {fr : Fin m → ℤ} (hκ : ∀ k, κ k = fr (hL.baseOf k))
    (hA : ∀ c, (A.corePair c).sphereLinkingNumber 0 1 = fr c) :
    ∃ Φ : ℂ × ℝ → M, IsBookMap n (framedMonodromy w κ) Φ ∧
      ∀ y, (slab y).1 ∈ pageInterior n → (∀ k : Fin n, 1 / 12 < ‖(slab y).1 - k.val‖) →
        (slab y).2 ∈ Ioo (0 : ℝ) 1 → ContMDiffAt (𝓡 3) J ∞ (fun y => Φ (slab y)) y ∧
          (Manifold.Orientation.euclidean 3).PreservesAt (-o) (fun y => Φ (slab y)) y := by
  obtain ⟨T₀, ε, hε, hε', hT₀o, hT₀lk, hT₀⟩ := exists_roundTube hL
  set T₁ : Knot.Tube L := T₀.squash (fun _ => 1) fun _ => zero_le_one with hT₁def
  have hT₁ : ∀ c (y : ℝ × ℂ), T₁ c y =
      cyl (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * y.1) +
        (tubeScale ε y.2 * y.2.im, tubeScale ε y.2 * y.2.re))
        (Function.minimalPeriod (strandPerm w) (f c) * y.1) := fun c y => by
    rw [show T₁ c y = T₀ c (y.1, Knot.radialShrink 1 y.2) from rfl, hT₀, univBall_squash hε,
      pageDisc, hL.2, ← cyl_add]
    simp
  have hlk : ∀ c, (A.corePair c).sphereLinkingNumber 0 1 =
      ((T₀.toSphere.twist fr).corePair c).sphereLinkingNumber 0 1 := fun c => by
    rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT₀o, hT₀lk, hA,
      linkingMatrix_self hw, zero_add]
  obtain ⟨σ₀, hσ₀, -⟩ := exists_surgeryMap_of_framing hσ (T₀.toSphere.twist fr)
    (fun i => Knot.Tube.twist_preserves fr (hT₀o i)) hlk (T₁.toSphere.twist fr) fun c y => by
      rw [Knot.Tube.twist_apply, Knot.Tube.twist_apply, ← radialShrink_mul]
      · rfl
      · rw [show (fr c : ℂ) * (y.1 : ℂ) = ((fr c * y.1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_exp_ofReal_mul_I]
  have hσ₀' := hσ₀
  obtain ⟨hT2, -, h, r, s, hemb, hsm, ⟨oU, hUY, hUM⟩, hhs, -, hcov, hdet, hglue, hinj, hcore⟩ :=
    hσ₀'
  have hh : ∀ c, Continuous (h c) := fun c => (hhs c).continuous
  have hglue' : ∀ (c : Fin m) (y : L.toSphere.complement) (a u θ : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = (T₁.toSphere.twist fr) c
        (θ + (s c : ℝ) * a, Complex.exp ((u : ℂ) + ((-a : ℝ) : ℂ) * I)) →
      σ₀ y = h c (a, Complex.exp ((u : ℂ) + (θ : ℂ) * I)) := fun c y a u θ hy => by
    refine hglue c y a u θ ?_
    have hr : r c = -1 := by
      have := hdet c
      simp only [Pi.zero_apply, Pi.one_apply] at this
      linarith
    rw [hy, hr]
    simp
  refine ⟨framedMap κ hL σ₀ h, ⟨continuousOn_framedMap hL hw hκ hε hT₁ hemb hh hglue',
    fun y => ?_, framedMap_eq_iff hL hw hemb hinj hcore⟩, fun y hy hk ht => ?_⟩
  · obtain ⟨p, hp, t, ht, e⟩ := exists_framedMap_eq hL hh hglue' hcov y
    exact ⟨(p, t), ⟨hp, ht⟩, e⟩
  set F : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun z => Knot.stereoInv (seamBook w (-(slab z).2, (slab z).1)) with hF
  have hFσ : ∀ z, (slab z).1 ∈ pageInterior n → (∀ k : Fin n, 1 / 12 < ‖(slab z).1 - k.val‖) →
      (slab z).2 ∈ Ioo (0 : ℝ) 1 →
      F z ∈ L.toSphere.complement ∧ framedMap κ hL σ₀ h (slab z) = σ₀ (F z) := fun z hz hk ht => by
    have hp := pageInterior_subset_page n hz
    have e : framedBook w κ (slab z) = F z := by
      rw [framedBook, holeTurn_of_far κ fun k => (hk k).le, book_eq_seamBook hp hz.1 ht.1.le]
    exact ⟨e ▸ framedBook_mem_complement κ hL hp hz.2 ⟨ht.1.le, ht.2.le⟩,
      (framedMap_of_off hL hz.2 _).trans (congrArg σ₀ e)⟩
  have hev : (fun z => framedMap κ hL σ₀ h (slab z)) =ᶠ[𝓝 y] σ₀ ∘ F := by
    have h₁ : ∀ᶠ z in 𝓝 y, (slab z).1 ∈ pageInterior n :=
      continuous_slab.fst.continuousAt.eventually_mem ((isOpen_pageInterior n).mem_nhds hy)
    have h₂ : ∀ᶠ z in 𝓝 y, ∀ k : Fin n, 1 / 12 < ‖(slab z).1 - k.val‖ :=
      eventually_all.2 fun k => (continuous_slab.fst.sub
        continuous_const).norm.continuousAt.eventually_const_lt (hk k)
    have h₃ : ∀ᶠ z in 𝓝 y, (slab z).2 ∈ Ioo (0 : ℝ) 1 :=
      continuous_slab.snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht)
    filter_upwards [h₁, h₂, h₃] with z h₁ h₂ h₃ using (hFσ z h₁ h₂ h₃).2
  obtain ⟨hC, hCo⟩ := contDiffAt_seamBook_slab (w := w) hy
  have hFs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ F y :=
    Knot.contMDiff_stereoInv.contMDiffAt.comp y hC.contMDiffAt
  have hFo : (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.sphereOrientation 3) F y :=
    Manifold.Orientation.PreservesAt.comp (g := Knot.stereoInv)
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (Knot.preserves_stereoInv _)) hCo
      (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      (hC.contMDiffAt.mdifferentiableAt (by simp))
  set z : L.toSphere.complement := ⟨F y, (hFσ y hy hk ht).1⟩
  have hs : ContMDiffAt (𝓡 3) J ∞ σ₀ (F y) := contMDiffAt_subtype_iff.1 (hsm z)
  refine ⟨(hs.comp y hFs).congr_of_eventuallyEq hev,
    Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ hev.symm⟩
  exact Manifold.Orientation.PreservesAt.comp (g := σ₀)
    (Manifold.Orientation.preservesAt_neg_neg_iff.2
      (Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val) (hUY z) (hUM z)
        (hs.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))))
    hFo (hs.mdifferentiableAt (by simp)) (hFs.mdifferentiableAt (by simp))

end Surgery

/-- **Surgery on a framed closed pure braid has an open book** whose monodromy is the braid followed
by the framings; away from the holes and the outer circle the page times the interval reverses the
orientation. -/
theorem exists_isSurgery_isBookMap {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : IsClosedBraidFrom w id L) (hw : strandPerm w = 1) (κ : Fin n → ℤ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M) (Φ : ℂ × ℝ → M), Kirby.IsSurgery ⟨L.toSphere, κ⟩ M o ∧
      IsBookMap n (framedMonodromy w κ) Φ ∧
      ∀ y, (slab y).1 ∈ pageInterior n → (∀ k : Fin n, 1 / 12 < ‖(slab y).1 - k.val‖) →
        (slab y).2 ∈ Ioo (0 : ℝ) 1 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => Φ (slab y)) y ∧
          (Manifold.Orientation.euclidean 3).PreservesAt (-o) (fun y => Φ (slab y)) y := by
  obtain ⟨T, hT, hlk⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toSphere κ
  obtain ⟨M, _, _, _, o, hs⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T hT
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨σ, hσ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hs
  obtain ⟨h, g, h₁, h₂, h₃⟩ := Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_isBookMap hL hw hσ (κ := κ) (fr := κ)
    (fun k => congrArg κ (apply_baseOf hL hw k).symm) hlk
  exact ⟨M, inferInstance, hσ.1, inferInstance, inferInstance, o, Φ,
    ⟨inferInstance, T, hlk, h, g, h₁, h₂, h₃⟩, hΦ, hΦ'⟩

end ReshetikhinTuraev.BookValue

end
