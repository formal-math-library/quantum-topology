/-
Parabolic representations of the groups of the closed word of the knot 5₂ and of its mirror image.
-/
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.SeifertTube
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.StateSum
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.KnotHolonomyLift

/-!
# The parabolic representations of the knot `5₂`

A homomorphism to `SL(2, ℂ)` of the Wirtinger group of the closure of `σ₁ σ₂ σ₁⁻¹ σ₂ σ₁ σ₁`, or
of its mirror image, with non-commutative image and a meridian at `!![1, 1; 0, 1]` is, up to a
translation, given by `!![1, 0; u, 1]` at a second meridian with `u ^ 3 + u ^ 2 + 2 u + 1 = 0`.
The longitude is then minus the translation by `∓(4 u ^ 2 + 4 u + 10)`, so the sign of its
imaginary part picks the complex root: `-q ^ 2` for a shape `q` of the gluing of three tetrahedra
or its conjugate.

## Main results

* `VolumeConjecture.Expansion.FiveTwo.exists_standard_word`
* `VolumeConjecture.Expansion.FiveTwo.exists_standard_mirror`
* `VolumeConjecture.Expansion.FiveTwo.exists_isShape_word`
* `VolumeConjecture.Expansion.FiveTwo.exists_isShape_mirror`
-/

open scoped MatrixGroups Real

open Matrix Canon Canon.LinkDiagram Canon.UpperHalfSpace3

open Canon.FiveTwo (word cr IsShape lowerMeridian)

noncomputable section

namespace VolumeConjecture.Expansion.FiveTwo

/-- The parabolic matrix `!![1, 0; u, 1]`. -/
def lowerMatrix (u : ℂ) : SL(2, ℂ) :=
  ⟨!![1, 0; u, 1], by simp [det_fin_two]⟩

/-- The entries of the inverse of a translation and of a lower parabolic matrix. -/
theorem coe_inv_translationMatrix_lowerMatrix (u : ℂ) :
    (((translationMatrix u)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, -u; 0, 1] ∧
      (((lowerMatrix u)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; -u, 1] := by
  constructor <;> rw [SpecialLinearGroup.coe_inv] <;>
    simp [translationMatrix, lowerMatrix, adjugate_fin_two_of]

/-- A trace two conjugate of a translation that does not commute with `!![1, 1; 0, 1]` becomes a
lower parabolic matrix after conjugation by a translation. -/
theorem exists_conj_eq_lowerMatrix {y : SL(2, ℂ)} (htr : y.1.trace = 2) (hy : y.1 1 0 ≠ 0) :
    y = translationMatrix ((y.1 0 0 - 1) / y.1 1 0) * lowerMatrix (y.1 1 0) *
      (translationMatrix ((y.1 0 0 - 1) / y.1 1 0))⁻¹ := by
  have hdet : y.1 0 0 * y.1 1 1 - y.1 0 1 * y.1 1 0 = 1 := by
    rw [← det_fin_two]; exact y.2
  rw [trace_fin_two] at htr
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    (coe_inv_translationMatrix_lowerMatrix _).1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [translationMatrix, lowerMatrix] <;> field_simp <;>
    grind

/-- A conjugate of a translation has trace two. -/
theorem trace_conj_of_isConj {x y : SL(2, ℂ)} (h : IsConj x y) : y.1.trace = x.1.trace := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, trace_mul_comm, ← Matrix.mul_assoc,
    ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- Without free circles the arcs generate the Wirtinger group. -/
theorem range_eq_closure {D : LinkDiagram} (hD : D.numFreeCircles = 0) {G : Type*} [Group G]
    (σ : D.WirtingerGroup →* G) :
    σ.range = Subgroup.closure (Set.range fun x => σ (D.arcGen x)) := by
  have : IsEmpty (Fin D.numFreeCircles) := by rw [hD]; infer_instance
  have hgen : Subgroup.closure (Set.range D.arcGen) = ⊤ := by
    refine eq_top_iff.2 ((PresentedGroup.closure_range_of D.wirtingerRels).ge.trans
      ((Subgroup.closure_le _).2 ?_))
    rintro _ ⟨x | k, rfl⟩
    exacts [Subgroup.subset_closure ⟨x, rfl⟩, isEmptyElim k]
  rw [MonoidHom.range_eq_map, ← hgen, MonoidHom.map_closure, ← Set.range_comp]
  rfl

/-- A translation commutes with translations. -/
theorem translationMatrix_commute (a b : ℂ) :
    Commute (translationMatrix a) (translationMatrix b) :=
  Subtype.ext (by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    simp [translationMatrix, add_comm])

/-- The entries of the powers of `!![1, 1; 0, 1]` that the longitudes need. -/
theorem coe_translationMatrix_one_zpow :
    ((translationMatrix 1 ^ (-4 : ℤ) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, -4; 0, 1] ∧
      ((translationMatrix 1 ^ (4 : ℤ) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 4; 0, 1] := by
  have h : ((translationMatrix 1 ^ 4 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 4; 0, 1] := by
    rw [SpecialLinearGroup.coe_pow]
    norm_num [translationMatrix, pow_succ, Matrix.mul_fin_two]
  refine ⟨?_, h⟩
  rw [_root_.zpow_neg, SpecialLinearGroup.coe_inv]
  exact (congrArg adjugate h).trans (by simp [adjugate_fin_two_of])

/-- Translations fix minus a translation under conjugation. -/
theorem conj_neg_translationMatrix (a b : ℂ) :
    MulAut.conj (translationMatrix a) (-translationMatrix b) = -translationMatrix b := by
  rw [MulAut.conj_apply, mul_neg, neg_mul, (translationMatrix_commute a b).eq,
    mul_inv_cancel_right]

/-- The mirror image of a knot diagram is a knot diagram. -/
theorem isKnotDiagram_mirror (D : LinkDiagram) (hD : D.IsKnotDiagram) :
    D.mirror.IsKnotDiagram :=
  (UnorientedDiagram.numComponents_rotate _ _).trans hD

/-- A translation is determined by the isometry of minus it. -/
theorem eq_of_toIsometryEquiv_eq {a b : ℂ}
    (h : toIsometryEquiv (-translationMatrix a) = toIsometryEquiv (translationMatrix b)) :
    b = a := by
  rcases eq_or_eq_neg_of_toIsometryEquiv_eq h with h | h
  · have h0 := congrArg (fun A : SL(2, ℂ) => A.1 0 0) h
    rw [SpecialLinearGroup.coe_neg] at h0
    norm_num [translationMatrix] at h0
  · simpa [translationMatrix] using (congrArg (fun A : SL(2, ℂ) => A.1 0 1) (neg_injective h)).symm

/-- If all the meridians are in the group of two of them, the first at `!![1, 1; 0, 1]`, and the
image is not commutative, the second is a lower parabolic matrix up to a translation. -/
theorem exists_frame {D : LinkDiagram} (hD : D.numFreeCircles = 0) (hK : D.IsKnotDiagram)
    (σ : D.WirtingerGroup →* SL(2, ℂ)) (hne : ∃ a b, ¬ Commute (σ a) (σ b))
    {x y : Fin D.numCrossings × Fin 4} (hx : σ (D.arcGen x) = translationMatrix 1)
    (hxy : ∀ z, σ (D.arcGen z) ∈ Subgroup.closure {σ (D.arcGen x), σ (D.arcGen y)}) :
    ∃ (u t : ℂ) (σ' : D.WirtingerGroup →* SL(2, ℂ)),
      σ = (MulAut.conj (translationMatrix t)).toMonoidHom.comp σ' ∧
        σ' (D.arcGen x) = translationMatrix 1 ∧ σ' (D.arcGen y) = lowerMatrix u ∧ u ≠ 0 ∧
        σ'.range = Subgroup.closure {translationMatrix 1, lowerMatrix u} := by
  have htr : (σ (D.arcGen y)).1.trace = 2 := by
    rw [trace_conj_of_isConj (σ.map_isConj (D.isWirtingerLabelling_arcGen.isConj hK x y)), hx]
    simp [translationMatrix, trace_fin_two]; norm_num
  have hrange : σ.range = Subgroup.closure {σ (D.arcGen x), σ (D.arcGen y)} := by
    rw [range_eq_closure hD σ]
    refine le_antisymm ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 hxy))
      ((Subgroup.closure_le _).2 (Set.pair_subset ?_ ?_))
    exacts [Subgroup.subset_closure ⟨x, rfl⟩, Subgroup.subset_closure ⟨y, rfl⟩]
  have hc : (σ (D.arcGen y)).1 1 0 ≠ 0 := by
    intro h0
    obtain ⟨a, b, hab⟩ := hne
    have hdet : (σ (D.arcGen y)).1 0 0 * (σ (D.arcGen y)).1 1 1 = 1 := by
      have := (σ (D.arcGen y)).2
      rw [det_fin_two, h0, mul_zero, sub_zero] at this
      exact this
    have h00 : (σ (D.arcGen y)).1 0 0 = 1 := by
      rw [trace_fin_two] at htr
      have : ((σ (D.arcGen y)).1 0 0 - 1) ^ 2 = 0 := by
        linear_combination (-(1 : ℂ)) * hdet + (σ (D.arcGen y)).1 0 0 * htr
      exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this)
    have hy : σ (D.arcGen y) = translationMatrix ((σ (D.arcGen y)).1 0 1) := by
      rw [trace_fin_two] at htr
      refine Subtype.ext ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [translationMatrix, h00, h0]
      linear_combination htr - h00
    rw [hx, hy] at hrange
    refine hab ?_
    have hab' : σ.range ≤ Subgroup.centralizer ({σ a} : Set SL(2, ℂ)) := by
      have ha : σ a ∈ Subgroup.centralizer ({translationMatrix 1,
          translationMatrix ((σ (D.arcGen y)).1 0 1)} : Set SL(2, ℂ)) := by
        refine (hrange.le.trans ((Subgroup.closure_le _).2 ?_)) ⟨a, rfl⟩
        rintro _ (rfl | rfl) <;> rintro _ (rfl | rfl) <;> exact (translationMatrix_commute _ _).eq
      rw [hrange, Subgroup.closure_le]
      exact fun z hz => Subgroup.mem_centralizer_singleton_iff.2
        (Subgroup.mem_centralizer_iff.1 ha z hz)
    exact (Subgroup.mem_centralizer_singleton_iff.1 (hab' ⟨b, rfl⟩)).symm
  obtain ⟨u, hu, t, hy⟩ : ∃ u, u ≠ 0 ∧ ∃ t, σ (D.arcGen y) =
      translationMatrix t * lowerMatrix u * (translationMatrix t)⁻¹ :=
    ⟨_, hc, _, exists_conj_eq_lowerMatrix htr hc⟩
  have hTx : (translationMatrix t)⁻¹ * translationMatrix 1 * translationMatrix t =
      translationMatrix 1 := by
    rw [mul_assoc, (translationMatrix_commute 1 t).eq, inv_mul_cancel_left]
  have hTy : (translationMatrix t)⁻¹ * σ (D.arcGen y) * translationMatrix t = lowerMatrix u := by
    rw [hy]; group
  refine ⟨u, t, (MulAut.conj (translationMatrix t)⁻¹).toMonoidHom.comp σ, ?_, ?_, ?_, hu, ?_⟩
  · ext1 a; simp [mul_assoc]
  · simpa [hx] using hTx
  · simpa using hTy
  · rw [MonoidHom.range_comp, hrange, MonoidHom.map_closure, Set.image_pair]
    simp [hx, hTx, hTy]

/-! ### The closed word -/

/-- The visits of the closed word from the lower one of its fifth crossing. -/
def wordVisit (j : ℕ) : Fin word.closureDiagram.numCrossings × Bool :=
  ![(cr 4, false), (cr 5, true), (cr 0, false), (cr 1, false), (cr 3, true), (cr 4, true),
    (cr 5, false), (cr 0, true), (cr 2, true), (cr 3, false), (cr 1, true), (cr 2, false)]
    (Fin.ofNat 12 j)

/-- The visits make one traversal. -/
theorem wordVisit_spec :
    (∀ j < 12, word.closureDiagram.edge ((wordVisit j).1,
        word.closureDiagram.outSlot (wordVisit j).1 (wordVisit j).2) =
      ((wordVisit (j + 1)).1,
        word.closureDiagram.inSlot (wordVisit (j + 1)).1 (wordVisit (j + 1)).2)) ∧
      wordVisit 12 = wordVisit 0 ∧ ∀ j, 0 < j → j < 12 → wordVisit j ≠ wordVisit 0 := by
  have h1 : ∀ j : Fin 12, word.closureDiagram.edge ((wordVisit j).1,
      word.closureDiagram.outSlot (wordVisit j).1 (wordVisit j).2) =
      ((wordVisit (j + 1)).1,
        word.closureDiagram.inSlot (wordVisit (j + 1)).1 (wordVisit (j + 1)).2) := by
    decide +kernel
  have h2 : ∀ j : Fin 12, 0 < (j : ℕ) → wordVisit j ≠ wordVisit 0 := by decide +kernel
  exact ⟨fun j hj => h1 ⟨j, hj⟩, by decide +kernel, fun j h0 hj => h2 ⟨j, hj⟩ h0⟩

/-- The meridian of the closed word at which the visits begin. -/
def wordMeridian : word.closureDiagram.WirtingerGroup :=
  word.closureDiagram.arcGen
    ((wordVisit 0).1, word.closureDiagram.outSlot (wordVisit 0).1 (wordVisit 0).2)

/-- The longitude of the closed word along the visits. -/
def wordLongitude : word.closureDiagram.WirtingerGroup :=
  wordMeridian ^ (-∑ j ∈ Finset.range 12,
      word.closureDiagram.longitudeExponent (wordVisit (j + 1))) *
    ((List.range 12).map fun j => word.closureDiagram.arcGen ((wordVisit (j + 1)).1, 1) ^
      word.closureDiagram.longitudeExponent (wordVisit (j + 1))).reverse.prod

/-- **The parabolic representations of the closed word.** -/
theorem exists_standard_word {σ : word.closureDiagram.WirtingerGroup →* SL(2, ℂ)}
    (hμ : σ wordMeridian = translationMatrix 1) (hne : ∃ a b, ¬ Commute (σ a) (σ b)) :
    ∃ u t : ℂ, u ^ 3 + u ^ 2 + 2 * u + 1 = 0 ∧
      σ wordLongitude = -translationMatrix (-(4 * u ^ 2 + 4 * u + 10)) ∧
      σ.range = (Subgroup.closure {translationMatrix 1, lowerMatrix u}).map
        (MulAut.conj (translationMatrix t)).toMonoidHom := by
  have hD : word.closureDiagram.numFreeCircles = 0 := by decide +kernel
  have hW := isWirtingerLabelling_comp σ
  let g : Fin 6 → Fin 4 → SL(2, ℂ) := fun c s => σ (word.closureDiagram.arcGen (cr c, s))
  have he : ∀ {c d : Fin 6} {s t : Fin 4}, word.closureDiagram.edge (cr c, s) = (cr d, t) →
      g c s = g d t :=
    fun {c d s t} h =>
      ((congrArg (fun z => σ (word.closureDiagram.arcGen z)) h).symm.trans (hW.edge _)).symm
  have hu : ∀ c, g c 3 = g c 1 := fun c => (hW.upper (cr c)).symm
  have hl : ∀ c, g c 2 = if word.closureDiagram.isPositive (cr c) then g c 1 * g c 0 * (g c 1)⁻¹
    else (g c 1)⁻¹ * g c 0 * g c 1 := fun c => hW.lower (cr c)
  have hp : ∀ c, word.closureDiagram.isPositive (cr c) =
      ![true, true, false, true, true, true] c := by
    decide +kernel
  -- the six arcs
  have a00 : g 0 0 = g 5 1 := he (by decide +kernel)
  have a42 : g 4 2 = g 5 1 :=
    (he (by decide +kernel : word.closureDiagram.edge (cr 4, 2) = (cr 5, 3))).trans (hu 5)
  have a50 : g 5 0 = g 4 1 := he (by decide +kernel)
  have a31 : g 3 1 = g 4 1 :=
    (he (by decide +kernel : word.closureDiagram.edge (cr 3, 1) = (cr 4, 3))).trans (hu 4)
  have a12 : g 1 2 = g 4 1 :=
    ((he (by decide +kernel :
      word.closureDiagram.edge (cr 1, 2) = (cr 3, 3))).trans (hu 3)).trans a31
  have a52 : g 5 2 = g 0 1 :=
    (he (by decide +kernel : word.closureDiagram.edge (cr 5, 2) = (cr 0, 3))).trans (hu 0)
  have a21 : g 2 1 = g 0 1 := he (by decide +kernel)
  have a30 : g 3 0 = g 0 1 :=
    ((he (by decide +kernel :
      word.closureDiagram.edge (cr 3, 0) = (cr 2, 3))).trans (hu 2)).trans a21
  have a10 : g 1 0 = g 0 2 := he (by decide +kernel)
  have a20 : g 2 0 = g 1 1 := he (by decide +kernel)
  have a32 : g 3 2 = g 1 1 :=
    (he (by decide +kernel : word.closureDiagram.edge (cr 3, 2) = (cr 1, 3))).trans (hu 1)
  have a40 : g 4 0 = g 2 2 := he (by decide +kernel)
  have c0 := hl 0
  have c2 := hl 2
  have c3 := hl 3
  have c4 := hl 4
  have c5 := hl 5
  simp [hp, a00, a42, a50, a31, a52, a21, a30, a20, a32, a40] at c0 c2 c3 c4 c5
  have d5 : g 2 2 = (g 4 1)⁻¹ * g 5 1 * g 4 1 := by rw [c4]; group
  have d3 : g 1 1 = g 0 1 * g 2 2 * (g 0 1)⁻¹ := by rw [c2]; group
  -- all arcs are in the group of two of them
  have hxy : ∀ z, σ (word.closureDiagram.arcGen z) ∈
      Subgroup.closure {σ (word.closureDiagram.arcGen (cr 5, 1)),
        σ (word.closureDiagram.arcGen (cr 4, 1))} := by
    set H := Subgroup.closure {σ (word.closureDiagram.arcGen (cr 5, 1)),
      σ (word.closureDiagram.arcGen (cr 4, 1))}
    have hx : g 5 1 ∈ H := Subgroup.subset_closure (.inl rfl)
    have hy : g 4 1 ∈ H := Subgroup.subset_closure (.inr rfl)
    have h1 : g 0 1 ∈ H := c5 ▸ mul_mem (mul_mem hx hy) (inv_mem hx)
    have h2 : g 0 2 ∈ H := c0 ▸ mul_mem (mul_mem h1 hx) (inv_mem h1)
    have h5 : g 2 2 ∈ H := d5 ▸ mul_mem (mul_mem (inv_mem hy) hx) hy
    have h3 : g 1 1 ∈ H := d3 ▸ mul_mem (mul_mem h1 h5) (inv_mem h1)
    suffices h : ∀ c s, g c s ∈ H from fun z => h z.1 z.2
    intro c s
    fin_cases c <;> fin_cases s <;>
      simp [hu, a00, a42, a50, a31, a12, a52, a21, a30, a10, a20, a32, a40, hx, hy, h1, h2, h3, h5]
  have hm : wordMeridian = word.closureDiagram.arcGen (cr 4, 2) :=
    congrArg word.closureDiagram.arcGen (by decide +kernel)
  obtain ⟨u, t, σ', hσ, hx, hy, hu0, hrange⟩ := exists_frame hD Canon.FiveTwo.word_isKnotDiagram σ
    hne (x := (cr 5, 1)) (y := (cr 4, 1)) (a42.symm.trans ((congrArg σ hm).symm.trans hμ)) hxy
  have key : ∀ {a b : word.closureDiagram.WirtingerGroup}, σ a = σ b → σ' a = σ' b := fun h => by
    simpa [hσ] using h
  let A : Fin 6 → Fin 4 → word.closureDiagram.WirtingerGroup := fun c s =>
    word.closureDiagram.arcGen (cr c, s)
  have b1 : (σ' (A 0 1)).1 = !![1 + u, -u; u, 1 - u] := by
    have : σ' (A 0 1) = translationMatrix 1 * lowerMatrix u * (translationMatrix 1)⁻¹ := by
      rw [← hx, ← hy, ← map_inv, ← map_mul, ← map_mul]
      exact key (by simpa [A, g] using c5)
    rw [this, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
      (coe_inv_translationMatrix_lowerMatrix _).1]
    simp [translationMatrix, lowerMatrix]
    ring_nf
  have b1' : ((σ' (A 0 1))⁻¹).1 = !![1 - u, u; -u, 1 + u] := by
    rw [SpecialLinearGroup.coe_inv, b1, adjugate_fin_two_of, neg_neg]
  have b5 : (σ' (A 2 2)).1 = !![1 + u, 1; -u ^ 2, 1 - u] := by
    have : σ' (A 2 2) = (lowerMatrix u)⁻¹ * translationMatrix 1 * lowerMatrix u := by
      rw [← hx, ← hy, ← map_inv, ← map_mul, ← map_mul]
      exact key (by simpa [A, g] using d5)
    rw [this, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
      (coe_inv_translationMatrix_lowerMatrix _).2]
    simp [translationMatrix, lowerMatrix]
    ring_nf
    trivial
  have hL : (translationMatrix 1).1 = !![1, 1; 0, 1] ∧ (lowerMatrix u).1 = !![1, 0; u, 1] :=
    ⟨rfl, rfl⟩
  have b3 : σ' (A 1 1) = lowerMatrix u * σ' (A 0 1) * (lowerMatrix u)⁻¹ := by
    rw [← hy, ← map_inv, ← map_mul, ← map_mul]
    exact key (by simpa [A, g] using c3)
  have hcubic : u ^ 3 + u ^ 2 + 2 * u + 1 = 0 := by
    have h : σ' (A 1 1) = σ' (A 0 1) * σ' (A 2 2) * (σ' (A 0 1))⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul]
      exact key (by simpa [A, g] using d3)
    rw [b3] at h
    have h00 := congrArg (fun M : SL(2, ℂ) => M.1 0 0) h
    simp only [SpecialLinearGroup.coe_mul, b1, b1', b5, hL.2,
      (coe_inv_translationMatrix_lowerMatrix u).2, Matrix.mul_fin_two] at h00
    simp at h00
    have : u * (u ^ 3 + u ^ 2 + 2 * u + 1) = 0 := by linear_combination h00
    exact (mul_eq_zero.1 this).resolve_left hu0
  refine ⟨u, t, hcubic, ?_, ?_⟩
  · have hlist : ((List.range 12).map fun j => ((wordVisit (j + 1)).1,
        word.closureDiagram.longitudeExponent (wordVisit (j + 1)))) =
        [(cr 5, 0), (cr 0, 1), (cr 1, 1), (cr 3, 0), (cr 4, 0), (cr 5, 1), (cr 0, 0), (cr 2, 0),
          (cr 3, 1), (cr 1, 0), (cr 2, -1), (cr 4, 1)] := by decide +kernel
    have hsum :
        ∑ j ∈ Finset.range 12, word.closureDiagram.longitudeExponent (wordVisit (j + 1)) = 4 := by
      decide +kernel
    have hlong : wordLongitude = wordMeridian ^ (-4 : ℤ) *
        (A 4 1 * (A 2 1)⁻¹ * A 3 1 * A 5 1 * A 1 1 * A 0 1) := by
      have := congrArg (fun l => (l.map fun p : Fin _ × ℤ =>
        word.closureDiagram.arcGen (p.1, 1) ^ p.2).reverse.prod) hlist
      simp only [List.map_map, Function.comp_def] at this
      rw [wordLongitude, hsum, this]
      simp [A, mul_assoc]
    have e21 : σ' (A 2 1) = σ' (A 0 1) := key a21
    have e31 : σ' (A 3 1) = lowerMatrix u := (key a31).trans hy
    have em : σ' wordMeridian = translationMatrix 1 := (key (hm ▸ a42)).trans hx
    have hx' : σ' (A 5 1) = translationMatrix 1 := hx
    have hy' : σ' (A 4 1) = lowerMatrix u := hy
    have hval : σ' wordLongitude = -translationMatrix (-(4 * u ^ 2 + 4 * u + 10)) := by
      rw [hlong]
      simp only [map_mul, map_inv, map_zpow, em, e21, e31, hx', hy', b3]
      refine Subtype.ext ?_
      rw [SpecialLinearGroup.coe_mul, coe_translationMatrix_one_zpow.1]
      simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg, b1, b1', hL,
        (coe_inv_translationMatrix_lowerMatrix u).2, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [translationMatrix]
      · linear_combination (2 - 13 * u - 6 * u ^ 2 - 11 * u ^ 3 - 4 * u ^ 4) * hcubic
      · linear_combination (-13 + 18 * u - u ^ 2 + 7 * u ^ 3 + 4 * u ^ 4) * hcubic
      · linear_combination (3 * u + 2 * u ^ 2 + 3 * u ^ 3 + u ^ 4) * hcubic
      · linear_combination (2 - 4 * u - 2 * u ^ 3 - u ^ 4) * hcubic
    rw [hσ, MonoidHom.comp_apply, hval]
    exact conj_neg_translationMatrix _ _
  · rw [hσ, MonoidHom.range_comp, hrange]

/-! ### The mirror image -/

/-- The crossing of a letter in the mirror image. -/
abbrev mcr (c : Fin 6) : Fin word.closureDiagram.mirror.numCrossings :=
  ⟨c, c.isLt⟩

/-- The visits of the mirror image from the lower one of its fifth crossing. -/
def mirrorVisit (j : ℕ) : Fin word.closureDiagram.mirror.numCrossings × Bool :=
  ![(mcr 4, false), (mcr 5, true), (mcr 0, false), (mcr 2, false), (mcr 3, true), (mcr 1, false),
    (mcr 2, true), (mcr 4, true), (mcr 5, false), (mcr 0, true), (mcr 1, true), (mcr 3, false)]
    (Fin.ofNat 12 j)

/-- The visits make one traversal. -/
theorem mirrorVisit_spec :
    (∀ j < 12, word.closureDiagram.mirror.edge ((mirrorVisit j).1,
        word.closureDiagram.mirror.outSlot (mirrorVisit j).1 (mirrorVisit j).2) =
      ((mirrorVisit (j + 1)).1,
        word.closureDiagram.mirror.inSlot (mirrorVisit (j + 1)).1 (mirrorVisit (j + 1)).2)) ∧
      mirrorVisit 12 = mirrorVisit 0 ∧ ∀ j, 0 < j → j < 12 → mirrorVisit j ≠ mirrorVisit 0 := by
  have h1 : ∀ j : Fin 12, word.closureDiagram.mirror.edge ((mirrorVisit j).1,
      word.closureDiagram.mirror.outSlot (mirrorVisit j).1 (mirrorVisit j).2) =
      ((mirrorVisit (j + 1)).1,
        word.closureDiagram.mirror.inSlot (mirrorVisit (j + 1)).1 (mirrorVisit (j + 1)).2) := by
    decide +kernel
  have h2 : ∀ j : Fin 12, 0 < (j : ℕ) → mirrorVisit j ≠ mirrorVisit 0 := by decide +kernel
  exact ⟨fun j hj => h1 ⟨j, hj⟩, by decide +kernel, fun j h0 hj => h2 ⟨j, hj⟩ h0⟩

/-- The meridian of the mirror image at which the visits begin. -/
def mirrorMeridian : word.closureDiagram.mirror.WirtingerGroup :=
  word.closureDiagram.mirror.arcGen
    ((mirrorVisit 0).1, word.closureDiagram.mirror.outSlot (mirrorVisit 0).1 (mirrorVisit 0).2)

/-- The longitude of the mirror image along the visits. -/
def mirrorLongitude : word.closureDiagram.mirror.WirtingerGroup :=
  mirrorMeridian ^ (-∑ j ∈ Finset.range 12,
      word.closureDiagram.mirror.longitudeExponent (mirrorVisit (j + 1))) *
    ((List.range 12).map fun j => word.closureDiagram.mirror.arcGen ((mirrorVisit (j + 1)).1, 1) ^
      word.closureDiagram.mirror.longitudeExponent (mirrorVisit (j + 1))).reverse.prod

/-- **The parabolic representations of the mirror image.** -/
theorem exists_standard_mirror {σ : word.closureDiagram.mirror.WirtingerGroup →* SL(2, ℂ)}
    (hμ : σ mirrorMeridian = translationMatrix 1) (hne : ∃ a b, ¬ Commute (σ a) (σ b)) :
    ∃ u t : ℂ, u ^ 3 + u ^ 2 + 2 * u + 1 = 0 ∧
      σ mirrorLongitude = -translationMatrix (4 * u ^ 2 + 4 * u + 10) ∧
      σ.range = (Subgroup.closure {translationMatrix 1, lowerMatrix u}).map
        (MulAut.conj (translationMatrix t)).toMonoidHom := by
  have hD : word.closureDiagram.mirror.numFreeCircles = 0 := by decide +kernel
  have hW := isWirtingerLabelling_comp σ
  let g : Fin 6 → Fin 4 → SL(2, ℂ) := fun c s =>
    σ (word.closureDiagram.mirror.arcGen (mcr c, s))
  have he : ∀ {c d : Fin 6} {s t : Fin 4}, word.closureDiagram.mirror.edge (mcr c, s) = (mcr d, t) →
      g c s = g d t :=
    fun {c d s t} h =>
      ((congrArg (fun z => σ (word.closureDiagram.mirror.arcGen z)) h).symm.trans (hW.edge _)).symm
  have hu : ∀ c, g c 3 = g c 1 := fun c => (hW.upper (mcr c)).symm
  have hl : ∀ c, g c 2 = if word.closureDiagram.mirror.isPositive (mcr c) then
      g c 1 * g c 0 * (g c 1)⁻¹ else (g c 1)⁻¹ * g c 0 * g c 1 := fun c => hW.lower (mcr c)
  have hp : ∀ c, word.closureDiagram.mirror.isPositive (mcr c) =
      ![false, false, true, false, false, false] c := by
    decide +kernel
  -- the six arcs
  have a00 : g 0 0 = g 5 1 :=
    (he (by decide +kernel : word.closureDiagram.mirror.edge (mcr 0, 0) = (mcr 5, 3))).trans (hu 5)
  have a42 : g 4 2 = g 5 1 := he (by decide +kernel)
  have a50 : g 5 0 = g 4 1 :=
    (he (by decide +kernel : word.closureDiagram.mirror.edge (mcr 5, 0) = (mcr 4, 3))).trans (hu 4)
  have a21 : g 2 1 = g 4 1 := he (by decide +kernel)
  have a12 : g 1 2 = g 4 1 :=
    ((he (by decide +kernel : word.closureDiagram.mirror.edge (mcr 1, 2) = (mcr 2, 3))).trans
      (hu 2)).trans a21
  have a52 : g 5 2 = g 0 1 := he (by decide +kernel)
  have a11 : g 1 1 = g 0 1 :=
    (he (by decide +kernel : word.closureDiagram.mirror.edge (mcr 1, 1) = (mcr 0, 3))).trans (hu 0)
  have a30 : g 3 0 = g 0 1 :=
    ((he (by decide +kernel : word.closureDiagram.mirror.edge (mcr 3, 0) = (mcr 1, 3))).trans
      (hu 1)).trans a11
  have a20 : g 2 0 = g 0 2 := he (by decide +kernel)
  have a10 : g 1 0 = g 3 1 :=
    (he (by decide +kernel : word.closureDiagram.mirror.edge (mcr 1, 0) = (mcr 3, 3))).trans (hu 3)
  have a22 : g 2 2 = g 3 1 := he (by decide +kernel)
  have a32 : g 3 2 = g 4 0 := he (by decide +kernel)
  have c0 := hl 0
  have c1 := hl 1
  have c2 := hl 2
  have c4 := hl 4
  have c5 := hl 5
  simp [hp, a00, a42, a50, a21, a12, a52, a11, a20, a10, a22] at c0 c1 c2 c4 c5
  have d5 : g 4 0 = g 4 1 * g 5 1 * (g 4 1)⁻¹ := by rw [c4]; group
  have d3 : g 3 1 = g 0 1 * g 4 1 * (g 0 1)⁻¹ := by rw [c1]; group
  -- all arcs are in the group of two of them
  have hxy : ∀ z, σ (word.closureDiagram.mirror.arcGen z) ∈
      Subgroup.closure {σ (word.closureDiagram.mirror.arcGen (mcr 5, 1)),
        σ (word.closureDiagram.mirror.arcGen (mcr 4, 1))} := by
    set H := Subgroup.closure {σ (word.closureDiagram.mirror.arcGen (mcr 5, 1)),
      σ (word.closureDiagram.mirror.arcGen (mcr 4, 1))}
    have hx : g 5 1 ∈ H := Subgroup.subset_closure (.inl rfl)
    have hy : g 4 1 ∈ H := Subgroup.subset_closure (.inr rfl)
    have h1 : g 0 1 ∈ H := c5 ▸ mul_mem (mul_mem (inv_mem hx) hy) hx
    have h2 : g 0 2 ∈ H := c0 ▸ mul_mem (mul_mem (inv_mem h1) hx) h1
    have h5 : g 4 0 ∈ H := d5 ▸ mul_mem (mul_mem hy hx) (inv_mem hy)
    have h3 : g 3 1 ∈ H := d3 ▸ mul_mem (mul_mem h1 hy) (inv_mem h1)
    suffices h : ∀ c s, g c s ∈ H from fun z => h z.1 z.2
    intro c s
    fin_cases c <;> fin_cases s <;>
      simp [hu, a00, a42, a50, a21, a12, a52, a11, a30, a20, a10, a22, a32, hx, hy, h1, h2, h3, h5]
  have hm : mirrorMeridian = word.closureDiagram.mirror.arcGen (mcr 4, 2) :=
    congrArg word.closureDiagram.mirror.arcGen (by decide +kernel)
  obtain ⟨u, t, σ', hσ, hx, hy, hu0, hrange⟩ := exists_frame hD
    (isKnotDiagram_mirror word.closureDiagram Canon.FiveTwo.word_isKnotDiagram) σ
    hne (x := (mcr 5, 1)) (y := (mcr 4, 1))
    (a42.symm.trans ((congrArg σ hm).symm.trans hμ)) hxy
  have key : ∀ {a b : word.closureDiagram.mirror.WirtingerGroup}, σ a = σ b → σ' a = σ' b :=
    fun h => by
    simpa [hσ] using h
  let A : Fin 6 → Fin 4 → word.closureDiagram.mirror.WirtingerGroup := fun c s =>
    word.closureDiagram.mirror.arcGen (mcr c, s)
  have b1 : (σ' (A 0 1)).1 = !![1 - u, -u; u, 1 + u] := by
    have : σ' (A 0 1) = (translationMatrix 1)⁻¹ * lowerMatrix u * translationMatrix 1 := by
      rw [← hx, ← hy, ← map_inv, ← map_mul, ← map_mul]
      exact key (by simpa [A, g] using c5)
    rw [this, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
      (coe_inv_translationMatrix_lowerMatrix _).1]
    simp [translationMatrix, lowerMatrix]
    ring_nf
    trivial
  have b1' : ((σ' (A 0 1))⁻¹).1 = !![1 + u, u; -u, 1 - u] := by
    rw [SpecialLinearGroup.coe_inv, b1, adjugate_fin_two_of, neg_neg]
  have hL : (translationMatrix 1).1 = !![1, 1; 0, 1] ∧ (lowerMatrix u).1 = !![1, 0; u, 1] :=
    ⟨rfl, rfl⟩
  have b2 : σ' (A 0 2) = (σ' (A 0 1))⁻¹ * translationMatrix 1 * σ' (A 0 1) := by
    rw [← hx, ← map_inv, ← map_mul, ← map_mul]
    exact key (by simpa [A, g] using c0)
  have b3 : σ' (A 3 1) = σ' (A 0 1) * lowerMatrix u * (σ' (A 0 1))⁻¹ := by
    rw [← hy, ← map_inv, ← map_mul, ← map_mul]
    exact key (by simpa [A, g] using d3)
  have hcubic : u ^ 3 + u ^ 2 + 2 * u + 1 = 0 := by
    have h : σ' (A 3 1) = lowerMatrix u * σ' (A 0 2) * (lowerMatrix u)⁻¹ := by
      rw [← hy, ← map_inv, ← map_mul, ← map_mul]
      exact key (by simpa [A, g] using c2)
    rw [b3, b2] at h
    have h01 := congrArg (fun M : SL(2, ℂ) => M.1 0 1) h
    simp only [SpecialLinearGroup.coe_mul, b1, b1', hL,
      (coe_inv_translationMatrix_lowerMatrix u).2, Matrix.mul_fin_two] at h01
    simp at h01
    linear_combination -h01
  refine ⟨u, t, hcubic, ?_, ?_⟩
  · have hlist : ((List.range 12).map fun j => ((mirrorVisit (j + 1)).1,
        word.closureDiagram.mirror.longitudeExponent (mirrorVisit (j + 1)))) =
        [(mcr 5, 0), (mcr 0, -1), (mcr 2, 1), (mcr 3, 0), (mcr 1, -1), (mcr 2, 0), (mcr 4, 0),
          (mcr 5, -1), (mcr 0, 0), (mcr 1, 0), (mcr 3, -1), (mcr 4, -1)] := by decide +kernel
    have hsum :
        ∑ j ∈ Finset.range 12, word.closureDiagram.mirror.longitudeExponent (mirrorVisit (j + 1)) =
          -4 := by
      decide +kernel
    have hlong : mirrorLongitude = mirrorMeridian ^ (4 : ℤ) *
        ((A 4 1)⁻¹ * (A 3 1)⁻¹ * (A 5 1)⁻¹ * (A 1 1)⁻¹ * A 2 1 * (A 0 1)⁻¹) := by
      have := congrArg (fun l => (l.map fun p : Fin _ × ℤ =>
        word.closureDiagram.mirror.arcGen (p.1, 1) ^ p.2).reverse.prod) hlist
      simp only [List.map_map, Function.comp_def] at this
      rw [mirrorLongitude, hsum, this]
      simp [A, mul_assoc]
    have e21 : σ' (A 2 1) = lowerMatrix u := (key a21).trans hy
    have e11 : σ' (A 1 1) = σ' (A 0 1) := key a11
    have em : σ' mirrorMeridian = translationMatrix 1 := (key (hm ▸ a42)).trans hx
    have hx' : σ' (A 5 1) = translationMatrix 1 := hx
    have hy' : σ' (A 4 1) = lowerMatrix u := hy
    have hval : σ' mirrorLongitude = -translationMatrix (4 * u ^ 2 + 4 * u + 10) := by
      rw [hlong]
      simp only [map_mul, map_inv, map_zpow, em, e21, e11, hx', hy', b3, _root_.mul_inv_rev,
        inv_inv]
      refine Subtype.ext ?_
      rw [SpecialLinearGroup.coe_mul, coe_translationMatrix_one_zpow.2]
      simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg, b1, b1', hL,
        coe_inv_translationMatrix_lowerMatrix, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [translationMatrix]
      · linear_combination (2 - 13 * u - 6 * u ^ 2 - 11 * u ^ 3 - 4 * u ^ 4) * hcubic
      · linear_combination (13 - 18 * u + u ^ 2 - 7 * u ^ 3 - 4 * u ^ 4) * hcubic
      · linear_combination (-3 * u - 2 * u ^ 2 - 3 * u ^ 3 - u ^ 4) * hcubic
      · linear_combination (2 - 4 * u - 2 * u ^ 3 - u ^ 4) * hcubic
    rw [hσ, MonoidHom.comp_apply, hval]
    exact conj_neg_translationMatrix _ _
  · rw [hσ, MonoidHom.range_comp, hrange]

/-! ### The shapes -/

/-- The roots of the cubic whose longitude goes down come from the shape of the gluing. -/
theorem exists_isShape_of_im_pos {u : ℂ} (hu : u ^ 3 + u ^ 2 + 2 * u + 1 = 0)
    (h : 0 < (u ^ 2 + u).im) : ∃ q, IsShape q ∧ u = -q ^ 2 := by
  obtain ⟨a, b⟩ := u
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  simp [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im] at hre him h
  have hb0 : b ≠ 0 := fun h0 => by subst h0; linarith
  have hb2 : b ^ 2 = 3 * a ^ 2 + 2 * a + 2 := by
    refine mul_left_cancel₀ hb0 ?_
    linarith
  have ha : 8 * a ^ 3 + 8 * a ^ 2 + 6 * a + 1 = 0 := by
    linear_combination -hre - (3 * a + 1) * hb2
  have ha0 : a < 0 := by nlinarith [sq_nonneg a, sq_nonneg (2 * a + 1)]
  have ha1 : -(1 / 2) < a := by
    nlinarith [sq_nonneg (4 * a + 1), mul_self_nonneg (2 * a + 1)]
  have hb : 0 < b := by nlinarith
  set u : ℂ := ⟨a, b⟩
  have hu0 : u ≠ 0 := fun h0 => hb0 (congrArg Complex.im h0)
  set q : ℂ := 1 + u⁻¹
  have hq2 : q ^ 2 = -u := by
    simp only [q]
    field_simp
    linear_combination hu
  refine ⟨q, ⟨?_, ?_⟩, by rw [hq2, neg_neg]⟩
  · rw [pow_succ, hq2]
    simp only [q]
    field_simp
    ring
  have hnorm : Complex.normSq u = a * a + b * b := rfl
  have hpos : 0 < a * a + b * b := by nlinarith
  have hre' : q.re = (4 * a ^ 2 + 3 * a + 2) / (a * a + b * b) := by
    simp only [q, Complex.add_re, Complex.inv_re, hnorm, Complex.one_re]
    rw [eq_div_iff hpos.ne', add_mul, div_mul_cancel₀ _ hpos.ne']
    show 1 * _ + a = _
    linear_combination hb2
  have him' : q.im = -b / (a * a + b * b) := by
    simp [q, Complex.inv_im, hnorm, u]
  have hq0 : 0 < q.re := hre' ▸ div_pos (by nlinarith [sq_nonneg (8 * a + 3)]) hpos
  have hi0 : q.im < 0 := him' ▸ div_neg_of_neg_of_pos (by linarith) hpos
  obtain ⟨h2r, h2i⟩ : q.re * q.re - q.im * q.im = -a ∧ 2 * q.re * q.im = -b := by
    have h1 := congrArg Complex.re hq2
    have h2 := congrArg Complex.im hq2
    simp [pow_two, u] at h1 h2
    exact ⟨h1, by linarith⟩
  have hlow : -1 < q.im / q.re := by
    rw [lt_div_iff₀ hq0]; nlinarith
  have hhigh : q.im / q.re < -(Real.sqrt 3)⁻¹ := by
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hs : 0 < Real.sqrt 3 := by positivity
    -- `b ^ 2 > 3 a ^ 2` gives `q.re ^ 2 < 3 q.im ^ 2`
    have h4 : q.re * q.re < 3 * (q.im * q.im) := by
      by_contra hle
      have e : (q.re * q.re + q.im * q.im) ^ 2 = a * a + b * b := by
        linear_combination (q.re * q.re - q.im * q.im - a) * h2r + (2 * q.re * q.im - b) * h2i
      have e' : q.re * q.re + q.im * q.im ≤ -2 * a := by linarith
      nlinarith [mul_le_mul e' e' (by nlinarith) (by linarith)]
    rw [div_lt_iff₀ hq0, neg_mul, lt_neg, inv_mul_lt_iff₀ hs]
    nlinarith [mul_pos hs (neg_pos.2 hi0)]
  have hπ := Real.pi_pos
  have harg := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hq0))
  constructor
  · by_contra hle
    have := Real.strictMonoOn_tan.monotoneOn ⟨harg.1, harg.2⟩
      ⟨by linarith, by linarith⟩ (not_lt.1 hle)
    rw [Complex.tan_arg, Real.tan_neg, Real.tan_pi_div_four] at this
    linarith
  · by_contra hle
    have := Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨harg.1, harg.2⟩ (not_lt.1 hle)
    rw [Complex.tan_arg, Real.tan_neg, Real.tan_pi_div_six, one_div] at this
    linarith

/-- For the closed word a longitude with translation below the real line selects the shape of the
gluing. -/
theorem exists_isShape_word {σ : word.closureDiagram.WirtingerGroup →* SL(2, ℂ)}
    (hμ : σ wordMeridian = translationMatrix 1) (hne : ∃ a b, ¬ Commute (σ a) (σ b)) {τ : ℂ}
    (hl : toIsometryEquiv (σ wordLongitude) = toIsometryEquiv (translationMatrix τ))
    (hτ : τ.im < 0) :
    ∃ q t, IsShape q ∧ σ.range =
      (Subgroup.closure {translationMatrix 1, lowerMeridian q}).map
        (MulAut.conj (translationMatrix t)).toMonoidHom := by
  obtain ⟨u, t, hu, hval, hrange⟩ := exists_standard_word hμ hne
  have hτu : τ = -(4 * u ^ 2 + 4 * u + 10) := eq_of_toIsometryEquiv_eq (hval ▸ hl)
  obtain ⟨q, hq, rfl⟩ := exists_isShape_of_im_pos hu (by
    rw [hτu] at hτ
    simp [pow_two] at hτ ⊢
    linarith)
  exact ⟨q, t, hq, hrange⟩

/-- For the mirror image a longitude with translation below the real line selects the conjugate of
the shape of the gluing. -/
theorem exists_isShape_mirror {σ : word.closureDiagram.mirror.WirtingerGroup →* SL(2, ℂ)}
    (hμ : σ mirrorMeridian = translationMatrix 1) (hne : ∃ a b, ¬ Commute (σ a) (σ b)) {τ : ℂ}
    (hl : toIsometryEquiv (σ mirrorLongitude) = toIsometryEquiv (translationMatrix τ))
    (hτ : τ.im < 0) :
    ∃ q t, IsShape q ∧ σ.range =
      (Subgroup.closure {translationMatrix 1, lowerMatrix (starRingEnd ℂ (-q ^ 2))}).map
        (MulAut.conj (translationMatrix t)).toMonoidHom := by
  obtain ⟨u, t, hu, hval, hrange⟩ := exists_standard_mirror hμ hne
  have hτu : τ = 4 * u ^ 2 + 4 * u + 10 := eq_of_toIsometryEquiv_eq (hval ▸ hl)
  obtain ⟨q, hq, huq⟩ := exists_isShape_of_im_pos (u := starRingEnd ℂ u)
    (by simpa [map_ofNat] using congrArg (starRingEnd ℂ) hu) (by
      rw [hτu] at hτ
      simp [pow_two] at hτ ⊢
      linarith)
  exact ⟨q, t, hq, by rw [← huq, Complex.conj_conj]; exact hrange⟩

/-- The group of the gluing is that of the two meridians. -/
theorem group_gluing (q : ℂ) :
    (Canon.FiveTwo.gluing q).group =
      (Subgroup.closure {translationMatrix 1, lowerMeridian q}).map toIsometryEquiv := by
  refine le_antisymm ?_ ?_
  · rw [IdealGluing.group, Subgroup.closure_le]
    rintro _ ⟨⟨i, a⟩, rfl⟩
    refine Subgroup.mem_map_of_mem _ ?_
    set H := Subgroup.closure ({translationMatrix 1, lowerMeridian q} : Set SL(2, ℂ))
    have hA : translationMatrix 1 ∈ H := Subgroup.subset_closure (.inl rfl)
    have hB : lowerMeridian q ∈ H := Subgroup.subset_closure (.inr rfl)
    have hC : Canon.FiveTwo.commutatorMatrix q ∈ H :=
      mul_mem (mul_mem (mul_mem (inv_mem hA) (inv_mem hB)) hA) hB
    fin_cases i <;> fin_cases a <;>
      first | exact one_mem H | exact hA | exact inv_mem hA | exact hB | exact inv_mem hB |
        exact hC | exact inv_mem hC
  · rw [MonoidHom.map_closure, Subgroup.closure_le, Set.image_pair]
    exact Set.pair_subset (Subgroup.subset_closure ⟨(2, 0), rfl⟩)
      (Subgroup.subset_closure ⟨(1, 2), rfl⟩)

end VolumeConjecture.Expansion.FiveTwo
