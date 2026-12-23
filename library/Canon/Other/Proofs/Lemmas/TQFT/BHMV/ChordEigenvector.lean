import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ChordIdem
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.LoopValue
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LegLoops
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalDimension
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcSides
import Canon.Other.Proofs.TQFT.BHMV.Representation

/-!
# A common eigenvector of the chord curve and the curve across the first hole

At a primitive root of order `2 r`, `r` odd, the Jones–Wenzl idempotent on the two bundles of the
first of two petals of colour `(r - 5) / 2` gives a vector of the state space of the standard
handlebody on which the curve across the first hole acts by the eigenvalue of that colour and the
curve over the chord that cuts off the hole by that of colour `r - 5`. A probe through the band of
the row shows that the vector is not zero.

## Main results

* `Canon.BHMVPlanar.exists_chordEigenvector`
-/

noncomputable section

open Set Function Bundle CategoryTheory Module Polynomial
open Canon.PlanarMatching (petalSize loopCount)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein.LineKink (framed)
open Skein.BoxAlgebra (outsideBox upperLevel)
open Skein.Encircling (planarLift loopEigen rootPoly_dvd)

variable {g : ℕ}

/-- There is a chart of a band below the holes with the legs of a row strictly inside. -/
theorem exists_bandCharts (hg : 0 < g) (a : Fin g → ℕ) :
    ∃ (ξ η : ℝ → ℝ) (x : Fin (petalSize a) → ℝ), ContDiff ℝ ∞ ξ ∧ (∀ t, 0 < deriv ξ t) ∧
      ContDiff ℝ ∞ η ∧ (∀ t, 0 < deriv η t) ∧
      (∀ t, ξ t ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2)) ∧
      (∀ t, η t ∈ Ioo (-(26 / 25) : ℝ) (-(101 / 100))) ∧
      (∀ r, ξ (x r) = petalRow a r) ∧ ∀ r, |x r| < 1 := by
  have hσ : ∀ t, 0 < Real.sigmoid t ∧ Real.sigmoid t < 1 := fun t =>
    ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hin : ∀ r, (petalRow a r - 3 / 2) / (3 * g) ∈ range Real.sigmoid := fun r => by
    obtain ⟨j, s, i, rfl⟩ := PlanarMatching.exists_petalPlace a r
    have hj : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.2
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hx := legX_mem a j i
    simp only [petalCentre, mem_Ioo] at hx
    rw [Real.range_sigmoid, petalRow_place]
    refine ⟨div_pos ?_ (by linarith), (div_lt_one (by linarith)).2 ?_⟩ <;> cases s <;>
      linarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  choose w hw using hin
  set C := 1 + ∑ r, |w r|
  have hC : 0 < C := by positivity
  refine ⟨fun t => 3 / 2 + 3 * g * Real.sigmoid (C * t),
    fun t => -(26 / 25) + 3 / 100 * Real.sigmoid t, fun r => w r / C,
    contDiff_const.add (contDiff_const.mul ((contDiff_sigmoid.of_le le_top).comp
      (contDiff_const.mul contDiff_id))), fun t => ?_,
    contDiff_const.add (contDiff_const.mul (contDiff_sigmoid.of_le le_top)), fun t => ?_,
    fun t => ?_, fun t => ?_, fun r => ?_, fun r => ?_⟩
  · have h : HasDerivAt (fun t => 3 / 2 + 3 * (g : ℝ) * Real.sigmoid (C * t))
        (3 * g * (Real.sigmoid (C * t) * (1 - Real.sigmoid (C * t)) * (C * 1))) t :=
      (((Real.hasDerivAt_sigmoid _).comp t ((hasDerivAt_id t).const_mul C)).const_mul _).const_add _
    rw [h.deriv]
    have := hσ (C * t)
    exact mul_pos (by linarith) (mul_pos (mul_pos this.1 (by linarith)) (by linarith))
  · have h : HasDerivAt (fun t => -(26 / 25) + 3 / 100 * Real.sigmoid t)
        (3 / 100 * (Real.sigmoid t * (1 - Real.sigmoid t))) t :=
      ((Real.hasDerivAt_sigmoid _).const_mul _).const_add _
    rw [h.deriv]
    have := hσ t
    exact mul_pos (by norm_num) (mul_pos this.1 (by linarith))
  · obtain ⟨h₁, h₂⟩ := hσ (C * t)
    simp only [mem_Ioo]
    constructor <;> nlinarith
  · obtain ⟨h₁, h₂⟩ := hσ t
    simp only [mem_Ioo]
    constructor <;> linarith
  · simp only [mul_div_cancel₀ _ hC.ne', hw]
    field_simp
    ring
  · rw [abs_div, abs_of_pos hC, div_lt_one hC]
    linarith [Finset.single_le_sum (f := fun r => |w r|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ r)]

/-- An operator that sends the value of each matching to the value of the matching followed by one
element does so with every element. -/
theorem apply_mkQ_eq {K : Type*} [Field K] {δ : K} (hδ : δ ≠ 0) {N : ℕ} {V V' : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (T : Module.End K V') (p : V →ₗ[K] V') (val : TemperleyLieb δ N →ₗ[K] V)
    (w : TLCat.of δ N ⟶ TLCat.of δ N)
    (h : ∀ M : PlanarMatching N N, ∃ c : ℕ, T (δ ^ c • p (val (TL.diagram δ M))) =
      δ ^ c • p (val (TL.diagram δ M ≫ w)))
    (z : TLCat.of δ N ⟶ TLCat.of δ N) : T (p (val z)) = p (val (z ≫ w)) := by
  refine LinearMap.congr_fun (show T ∘ₗ p ∘ₗ val = p ∘ₗ val ∘ₗ Linear.rightComp K _ w from
    (TL.basis δ N N).ext fun M => ?_) z
  obtain ⟨c, hc⟩ := h M
  rw [map_smul, smul_right_inj (pow_ne_zero c hδ)] at hc
  rw [TL.basis_apply]
  exact hc

/-- Absorption carried along an equality of objects. -/
theorem comp_conj_eqToHom_eq_smul {K : Type*} [Field K] {δ : K} {X Y : TLCat δ} (h : X = Y)
    {u w : Y ⟶ Y} {c : K} (hc : u ≫ w = c • u) :
    (eqToHom h ≫ u ≫ eqToHom h.symm) ≫ eqToHom h ≫ w ≫ eqToHom h.symm =
      c • (eqToHom h ≫ u ≫ eqToHom h.symm) := by
  subst h
  simpa using hc

/-- Straight strands beside an element, bracketed in two ways along equalities of objects. -/
theorem conj_eqToHom_tensorHom_id {K : Type*} [Field K] {δ : K} {N n l m : ℕ}
    (h : N = n + l + m) (h' : N = n + (l + m)) (f : TLCat.of δ n ⟶ TLCat.of δ n) :
    eqToHom (TL.of_congr h') ≫ TL.tensorHom δ f (𝟙 (TLCat.of δ (l + m))) ≫
        eqToHom (TL.of_congr h'.symm) = eqToHom (TL.of_congr h) ≫
      TL.tensorHom δ (TL.tensorHom δ f (𝟙 (TLCat.of δ l))) (𝟙 (TLCat.of δ m)) ≫
        eqToHom (TL.of_congr h.symm) := by
  subst h
  rw [TL.tensorHom_assoc, TL.tensorHom_id_id]
  simp

variable {A : ℂˣ} {r : ℕ}

/-- The fourth power of a primitive root of twice an odd order has that order. -/
theorem isPrimitiveRoot_pow_four (hr : Odd r) (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) :
    IsPrimitiveRoot ((A : ℂ) ^ 4) r := by
  have h2 : IsPrimitiveRoot ((A : ℂ) ^ 2) r := hA.pow (by have := hr.pos; omega) rfl
  rw [show (A : ℂ) ^ 4 = ((A : ℂ) ^ 2) ^ 2 by ring]
  exact h2.pow_of_coprime 2 (Nat.coprime_two_left.2 hr)

/-- The eigenvalues of the two colours at the root. -/
theorem loopEigen_colours {k : ℕ} (hk : r = k + k + 5) (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) :
    loopEigen A (k + k) = -(((A : ℂ) ^ 2) ^ 4 + (((A : ℂ) ^ 2)⁻¹) ^ 4) ∧
      loopEigen A k = (A : ℂ) ^ 3 + ((A : ℂ)⁻¹) ^ 3 := by
  have hr : (A : ℂ) ^ r = -1 := by
    refine (sq_eq_one_iff.1 (by rw [← pow_mul, mul_comm, hA.pow_eq_one])).resolve_left
      (hA.pow_ne_one_of_pos_of_lt (by omega) (by omega))
  have h0 := A.ne_zero
  constructor
  · have e : (A : ℂ) ^ (2 * (k + k) + 2) * (A : ℂ) ^ 8 = 1 := by
      rw [← pow_add, show 2 * (k + k) + 2 + 8 = r + r by omega, pow_add, hr]
      norm_num
    rw [loopEigen, Units.val_inv_eq_inv_val, inv_pow, eq_inv_of_mul_eq_one_left e, inv_inv]
    field_simp
    ring
  · have e : (A : ℂ) ^ (2 * k + 2) * (A : ℂ) ^ 3 = -1 := by
      rw [← pow_add, show 2 * k + 2 + 3 = r by omega, hr]
    rw [loopEigen, Units.val_inv_eq_inv_val, inv_pow,
      show (A : ℂ) ^ (2 * k + 2) = -((A : ℂ) ^ 3)⁻¹ by
        rw [eq_neg_iff_add_eq_zero]; field_simp; linear_combination e]
    field_simp
    ring

section Window

variable {ξ η : ℝ → ℝ} {hξs : ContDiff ℝ ∞ ξ} {hξ' : ∀ t, 0 < deriv ξ t}
  {hηs : ContDiff ℝ ∞ η} {hη' : ∀ t, 0 < deriv η t}
  {hξ : ∀ t, ξ t ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2)}
  {hη : ∀ t, η t ∈ Ioo (-(26 / 25) : ℝ) (-(101 / 100))}
  {a : Fin g → ℕ} {D : PlanarMatching 0 (petalSize a)} {x : Fin (petalSize a) → ℝ}
  (hx : ∀ r, ξ (x r) = petalRow a r) (hx1 : ∀ r, |x r| < 1)
  {L₀ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
  (hL₀ : (inSpace L₀).support = framed (𝓡 3) (slabMap id) '' planarLift (petalNet a D))
  {δ : ℂ} (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0)
  {val : TemperleyLieb δ (petalSize a) →ₗ[ℂ]
    SkeinModule (standardHandlebodyOrientation [g]) ℂ A}
  (hval : Skein.BoxAlgebra.IsRowValue (legWindow hξs hξ' hηs hη' hξ hη)
    (outsideBox (legWindow hξs hξ' hηs hη' hξ hη) L₀) x val)
include hx hx1 hL₀ hδ hδ0 hval

/-- An operator that adds the loop of the window round the first legs multiplies values by an
element with the eigenvalue of a loop round them. -/
theorem exists_apply_eq_comp {T : Module.End ℂ (bhmvStateSpace ℂ A [g])} {n m : ℕ}
    (hnm : petalSize a = n + m)
    (hT : ∀ N Z : ℝ → ℝ, ContDiff ℝ ∞ N → (∀ t, 0 < deriv N t) → ContDiff ℝ ∞ Z →
      (∀ t, 0 < deriv Z t) → N (-1) = 0 → N 1 = 1 → Z 0 = 1 / 2 →
      (∀ t ∈ Icc (-1 : ℝ) 1, Z t ∈ Ioo (0 : ℝ) 1) →
      ∀ (y₁ u₀ u₁ c₀ : ℝ) (L X : FramedLink (𝓡 3) (standardHandlebodyUnion [g])),
        (inSpace L).image ⊆ legSpan a (η 0) → y₁ ∈ Ioo (η 0) (-(101 / 100)) → u₀ < u₁ →
        (u₀ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2) ∧ u₁ ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2)) →
        (∀ r, u₀ < petalRow a r ∧ ((r : ℕ) < n → petalRow a r < u₁) ∧
          (n ≤ r → u₁ < petalRow a r)) →
        c₀ ≠ 0 →
        (inSpace X).support = SegmentSlide.uprightSupport N Z (u₀, y₁) (u₁, y₁) c₀ ∪
          (inSpace L).support →
        T (bhmvStateSpace.vector ℂ A L) = bhmvStateSpace.vector ℂ A X)
    (z : TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize a)) :
    ∃ ℓ : TemperleyLieb δ n, TL.idCoeff ℓ = loopEigen A n ∧
      T (Submodule.mkQ _ (val z)) = Submodule.mkQ _ (val (z ≫ eqToHom (TL.of_congr hnm) ≫
          TL.tensorHom δ ℓ.asHom (𝟙 (TLCat.of δ m)) ≫ eqToHom (TL.of_congr hnm.symm))) := by
  have hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by rw [hδ]; ring
  obtain ⟨u₀, u₁, c₀, N, Z, ℓ, ⟨hN, hN', hZ, hZ', hN0, hN1, hZ0, hZm⟩, hc₀, hℓ, -, hu₀₁, hu',
    hcut, hy₁, H⟩ := exists_legLoop hx hx1 hL₀ hδA hδ0 hval (k := 0) (n := n) (m := m) (by omega)
  have hctx : eqToHom (TL.of_congr (δ := δ) (show petalSize a = 0 + n + m by omega)) ≫
      TL.tensorHom δ (TL.tensorHom δ (𝟙 (TLCat.of δ 0)) ℓ.asHom) (𝟙 (TLCat.of δ m)) ≫
      eqToHom (TL.of_congr (show 0 + n + m = petalSize a by omega)) =
      eqToHom (TL.of_congr hnm) ≫ TL.tensorHom δ ℓ.asHom (𝟙 (TLCat.of δ m)) ≫
        eqToHom (TL.of_congr hnm.symm) := by
    rw [TL.tensorHom_assoc, TL.id_zero_tensorHom]
    simp
  let p : SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ] bhmvStateSpace ℂ A [g] :=
    Submodule.mkQ _
  have hp : ∀ L, p (SkeinModule.mk _ ℂ A L) = bhmvStateSpace.vector ℂ A L := fun L => rfl
  refine ⟨ℓ, hℓ, apply_mkQ_eq hδ0 T p val _ (fun M => ?_) z⟩
  obtain ⟨c, L, X, hL, hX, eL, eX⟩ := H M
  rw [hctx] at eX
  refine ⟨c, ?_⟩
  rw [← map_smul p, ← map_smul p, ← eL, ← eX, hp, hp]
  exact hT N Z hN hN' hZ hZ' hN0 hN1 hZ0 hZm _ _ _ _ L X hL hy₁ hu₀₁ hu'
    (fun r => ⟨(hcut r).2.1 (Nat.zero_le _), fun h => (hcut r).2.2.1 (by omega),
      fun h => (hcut r).2.2.2 (by omega)⟩) hc₀ hX

/-- A value whose trace through the band does not vanish gives a vector that is not zero. -/
theorem mkQ_ne_zero_of_closureTrace {q : ℂ[X]} (hq : ∀ n ≤ r, Skein.Encircling.rootPoly A n ∣ q)
    (hq0 : q.eval δ ≠ 0) (hdet : ∀ n ≤ r, IsUnit (TL.gramMatrix δ n).det)
    (hak : ∀ j, a j + a j ≤ r) {E : PlanarMatching 0 (petalSize a)}
    {z : TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize a)}
    (hne : TL.closureTrace (TL.diagram δ D ≫ z ≫ TL.petalBand δ a a ≫ TL.diagram δ E.reflect) ≠ 0) :
    (Submodule.mkQ _ (val z) : bhmvStateSpace ℂ A [g]) ≠ 0 := by
  have hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by rw [hδ]; ring
  have hrow := (exists_legRow hξs hξ' hηs hη' hξ hη hx hx1 hL₀).1
  let p : SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ] bhmvStateSpace ℂ A [g] :=
    Submodule.mkQ _
  have hp : ∀ L, p (SkeinModule.mk _ ℂ A L) = bhmvStateSpace.vector ℂ A L := fun L => rfl
  choose G hG using fun j : Fin g => exists_petalBox_chart (four_le_netHeight g) (petalCentre j)
  obtain ⟨F, hF⟩ := exists_outerProbe G hG q hq hδ hdet a E
  let G' : (TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize a)) →ₗ[ℂ] ℂ :=
    q.eval δ ^ g • ((TL.closureTrace (X := TLCat.of δ 0)).comp
      ((Linear.leftComp ℂ _ (TL.diagram δ D)).comp
        (Linear.rightComp ℂ _ (TL.petalBand δ a a ≫ TL.diagram δ E.reflect))))
  have hlin : F ∘ₗ p ∘ₗ val = G' := (TL.basis δ _ _).ext fun M => by
    obtain ⟨c, L, hre⟩ := hrow.exists_realises (isLineFibred_regionProj g) M
    obtain ⟨lo, U, hlo, hU, hsupp, -, -⟩ :=
      exists_legBottom hξs hξ' hηs hη' hξ hη hx hx1 hL₀ hre
    have hv := hF a hak (D.comp M) (c + loopCount D M) lo U hlo hU L hsupp
    rw [← hp, hval M c L hre, map_smul, map_smul, smul_eq_mul] at hv
    rw [TL.basis_apply]
    refine mul_left_cancel₀ (pow_ne_zero c hδ0) (hv.trans ?_)
    simp only [G', LinearMap.smul_apply, LinearMap.comp_apply, Linear.leftComp_apply,
      Linear.rightComp_apply, smul_eq_mul]
    rw [← Category.assoc (TL.diagram δ D), TL.diagram_comp, Linear.smul_comp, map_smul,
      smul_eq_mul, pow_add]
    ring
  intro h0
  change p (val z) = 0 at h0
  have := LinearMap.congr_fun hlin z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h0, map_zero] at this
  exact mul_ne_zero (pow_ne_zero g hq0) hne this.symm

end Window

/-- **A common eigenvector.** At a primitive root of order `2 r`, `r ≥ 9` odd, some vector of the
state space of genus `g ≥ 2` is an eigenvector of the curve over the chord with the eigenvalue of
colour `r - 5` and of the curve across the first hole with that of colour `(r - 5) / 2`. -/
theorem exists_chordEigenvector (hg : 2 ≤ g) (hr : 9 ≤ r) (hr' : Odd r)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) :
    ∃ v : bhmvStateSpace ℂ A [g], v ≠ 0 ∧
      bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
          (SkeinAlgebra.mk _ ℂ A (StandardSurface.chordCurve g (i := 0) (by omega)).flatLift) v =
        (-(((A : ℂ) ^ 2) ^ 4 + (((A : ℂ) ^ 2)⁻¹) ^ 4)) • v ∧
      bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
          (SkeinAlgebra.mk _ ℂ A
            (StandardSurface.arcCurve g false (show 0 < g by omega)).flatLift) v =
        ((A : ℂ) ^ 3 + ((A : ℂ)⁻¹) ^ 3) • v := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, r = k + k + 5 := by
    obtain ⟨m, rfl⟩ := hr'
    exact ⟨m - 2, by omega⟩
  have hA4 := isPrimitiveRoot_pow_four hr' hA
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) := ⟨_, rfl⟩
  have hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by rw [hδ]; ring
  have hδ0 : δ ≠ 0 := fun h => by
    have h4 : (A : ℂ) ^ 4 = -1 := by
      have h0 := A.ne_zero
      rw [hδ, Units.val_inv_eq_inv_val] at h
      field_simp at h
      linear_combination -h
    exact hA4.pow_ne_one_of_pos_of_lt two_ne_zero (by omega) (by rw [h4]; norm_num)
  set a : Fin g → ℕ := fun j => if (j : ℕ) < 2 then k else 0 with ha
  have ha0 : a ⟨0, by omega⟩ = k := if_pos (by norm_num)
  have hq4 : IsPrimitiveRoot (((-A ^ 2 : ℂˣ) : ℂ) ^ 2) r := by
    push_cast
    rwa [neg_sq, ← pow_mul]
  have hδq : δ = ((-A ^ 2 : ℂˣ) : ℂ) + (((-A ^ 2)⁻¹ : ℂˣ) : ℂ) := by
    rw [hδA]; simp [inv_pow, sub_eq_add_neg]
  have hu : ∀ j : ℕ, 1 ≤ j → j < k + k + 1 → (Chebyshev.S ℂ j).eval δ ≠ 0 := fun j _ hj =>
    hδq ▸ chebyshevS_ne_zero_of_isPrimitiveRoot_sq hq4 (by omega)
  have hdet : ∀ n ≤ r - 3, IsUnit (TL.gramMatrix δ n).det := fun n hn =>
    hδ ▸ isUnit_det_gramMatrix_of_pow_four (by omega) hA4 (by omega)
  obtain ⟨h, D, E, hne⟩ := TL.exists_closureTrace_comp_band_ne_zero (δ := δ) hg (a := a) (k := k)
    (fun j hj => if_pos hj) (fun j hj => if_neg (by omega)) hu fun n hn => hdet n (by omega)
  set P := TL.jonesWenzl δ (k + k)
  have hP : TL.IsInternalClasp P :=
    (TL.isJonesWenzl_jonesWenzl_of_le hu (show k + k ≤ k + k + 1 by omega)).isInternalClasp
  set z : TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize a) := eqToHom (TL.of_congr h) ≫
    TL.tensorHom δ P.asHom (𝟙 (TLCat.of δ (k + k))) ≫ eqToHom (TL.of_congr h.symm) with hz
  -- the window over the legs
  obtain ⟨ξ, η, x, hξs, hξ', hηs, hη', hξ, hη, hx, hx1⟩ := exists_bandCharts (g := g) (by omega) a
  obtain ⟨L₀, hL₀⟩ := exists_link_petalNet a D
  obtain ⟨hrow, -⟩ := exists_legRow hξs hξ' hηs hη' hξ hη hx hx1 hL₀
  obtain ⟨val, hval⟩ := hrow.exists_isRowValue (A := A) (by simp)
    (isIntervalBundleWithZeroSection_regionProj g) hδA hδ0
  let p : SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ] bhmvStateSpace ℂ A [g] :=
    Submodule.mkQ _
  let φ : (TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize a)) →ₗ[ℂ] bhmvStateSpace ℂ A [g] :=
    p ∘ₗ val
  have hφ : ∀ y : TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize a), p (val y) = φ y :=
    fun y => rfl
  have hy₀ : -(3 / 2) < η 0 := by linarith [(hη 0).1]
  have hΦ := isTQFTOperator_bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
  -- absorption
  obtain ⟨e₁, e₂⟩ := loopEigen_colours hk hA
  have hIio : ∑ m ∈ Finset.Iio (⟨0, by omega⟩ : Fin g), 2 * a m = 0 :=
    Finset.sum_eq_zero fun m hm => absurd (Finset.mem_Iio.1 hm) (by simp [Fin.lt_def])
  obtain ⟨ℓ₁, hℓ₁, hT₁⟩ := exists_apply_eq_comp hx hx1 hL₀ hδ hδ0 hval (n := k + k) (m := k + k) h
    (fun N Z hN hN' hZ hZ' hN0 hN1 hZ0 hZm y₁ u₀ u₁ c₀ L X hL hy₁ hu hu' hcut hc₀ hX =>
      vector_eq_of_adds_chordKind hN hN' hZ hZ' hN0 hN1 hZ0 hZm hL ⟨0, by omega⟩
        (adds_flatLift_chordCurve (i := 0) (by omega) hΦ) hy₁ hy₀ hu hu' (n := k + k)
        (by simp [hIio, ha0]) hcut hc₀ hX) z
  have h' : petalSize a = k + (k + (k + k)) := by omega
  obtain ⟨ℓ₂, hℓ₂, hT₂⟩ := exists_apply_eq_comp hx hx1 hL₀ hδ hδ0 hval (n := k)
      (m := k + (k + k)) h'
    (fun N Z hN hN' hZ hZ' hN0 hN1 hZ0 hZm y₁ u₀ u₁ c₀ L X hL hy₁ hu hu' hcut hc₀ hX =>
      vector_eq_of_adds_meridianKind hN hN' hZ hZ' hN0 hN1 hZ0 hZm hL ⟨0, by omega⟩
        (adds_flatLift_arcCurve (k := 0) (by omega) hΦ) hy₁ hy₀ hu hu' hIio.symm ha0.symm
        (fun s => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => (hcut s).1,
          fun h => (hcut s).2.1 (by omega), fun h => (hcut s).2.2 (by omega)⟩) hc₀ hX) z
  refine ⟨p (val z), ?_, ?_, ?_⟩
  · exact mkQ_ne_zero_of_closureTrace (r := r - 3) hx hx1 hL₀ hδ hδ0 hval
      (q := ∏ j ∈ Finset.Icc 1 (r - 3), (Polynomial.X - Polynomial.C (loopEigen A j)))
      (fun n hn => rootPoly_dvd A hn)
      (hδ ▸ eval_prod_loopEigen_ne_zero (hA.pow (by omega) rfl) (by omega)) hdet
      (fun j => by simp only [ha]; split_ifs <;> omega) hne
  · rw [hT₁, ← e₁, ← hℓ₁, hz, comp_conj_eqToHom_eq_smul (TL.of_congr h)
      (TL.tensorHom_id_comp_clasp hP ℓ₁.asHom).2, hφ, hφ, map_smul]
  · have hsides : SkeinAlgebra.mk (StandardCollar.orientation g) ℂ A
        (StandardSurface.arcCurve g true (show 0 < g by omega)).flatLift =
      SkeinAlgebra.mk (StandardCollar.orientation g) ℂ A
        (StandardSurface.arcCurve g false (show 0 < g by omega)).flatLift :=
      SkeinAlgebra.mk_eq_of_isIsotopic _ _ _
        (StandardSurface.isIsotopic_arcCurve_sides (show 0 < g by omega)).flatLift
    refine (LinearMap.congr_fun
      (congrArg (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)) hsides.symm)
      _).trans ?_
    refine (hT₂.trans ?_).trans (congrArg (fun c : ℂ => c • p (val z)) (hℓ₂.trans e₂))
    have hw := conj_eqToHom_tensorHom_id (m := k + k) h h' ℓ₂.asHom
    refine (congrArg (fun y => p (val (z ≫ y))) hw).trans ?_
    rw [hz, comp_conj_eqToHom_eq_smul (TL.of_congr h)
      (TL.tensorHom_id_id_comp_clasp hP ℓ₂.asHom).2, hφ, hφ, map_smul]

end Canon.BHMVPlanar

end
