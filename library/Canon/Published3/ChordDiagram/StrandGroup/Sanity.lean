import Canon.Published3.ChordDiagram.StrandGroup
import Canon.StrandChord.CrossedProduct
import Canon.StrandChord.ElementaryValues
import Canon.Lemmas.Algebra.SkewMonoidAlgebraTensor
import Canon.Lemmas.StrandChord.ElementaryTangle
import Canon.Lemmas.StrandChord.KohnoDrinfeld
import Canon.Lemmas.StrandChord.PermuteChord

/-!
# Tests of the group of chord diagrams and permutations, and of the associator on blocks

* the product of two pairs, and the embedding of the group in the crossed product algebra;
* a permutation moves the end points of chords: on three strands the group is no direct product;
* `Φ_i` on three and on four strands, and for the first pair of strands;
* for the Knizhnik–Zamolodchikov associator `Φ_i` is the element `v` of Le, Murakami and Ohtsuki;
* the conjugates `Φ_i⁻¹ * (exp(u / 2) * s_i) * Φ_i` define a homomorphism of the braid group.
-/

namespace Published3

open StrandChord CompletedChordAlgebra SemidirectProduct Braid BraidGroup

/-! ### The group -/

section Group

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Property. The product of two pairs: `(D₁, s₁) * (D₂, s₂) = (D₁ * s₁(D₂), s₁ * s₂)`. -/
theorem strandGroup_mul (x y : StrandGroup R ι) :
    (x * y).left.val = x.left.val * permute R x.right y.left.val ∧
      (x * y).right = x.right * y.right :=
  ⟨rfl, rfl⟩

/-- Property. Every invertible element of the completed algebra and every permutation form one
element of the group. -/
theorem existsUnique_strandGroup (D : (CompletedChordAlgebra R ι)ˣ) (s : Equiv.Perm ι) :
    ∃! x : StrandGroup R ι, x.left = D ∧ x.right = s :=
  ⟨⟨D, s⟩, ⟨rfl, rfl⟩, fun _ h => SemidirectProduct.ext h.1 h.2⟩

/-- Link. For `n` strands the group embeds in the crossed product of the completed algebra of chord
diagrams with the group algebra of the symmetric group, as the group of the pairs `(D, s)` with an
invertible `D`. -/
theorem exists_strandGroup_crossedProduct [Nontrivial R] (n : ℕ) :
    ∃ f : StrandGroup R (Fin n) →* crossedProduct R n,
      Function.Injective f ∧ ∀ x, f x = crossedProduct.pair R x.left.val x.right := by
  let _ : MulSemiringAction (Equiv.Perm (Fin n)) (CompletedChordAlgebra R (Fin n)) :=
    CompletedChordAlgebra.permAction R n
  refine ⟨⟨⟨fun x => SkewMonoidAlgebra.single x.right x.left.val, rfl⟩, fun x y =>
    SkewMonoidAlgebra.single_mul_single.symm⟩, fun x y h => ?_, fun x => rfl⟩
  have h1 : SkewMonoidAlgebra.single x.right x.left.val =
      SkewMonoidAlgebra.single y.right y.left.val := h
  have hr : x.right = y.right := by
    by_contra hne
    have h0 := SkewMonoidAlgebra.eq_zero_of_single_eq_single h1 hne
    have h2 := x.left.mul_inv
    rw [h0, zero_mul] at h2
    exact one_ne_zero_of_nontrivial R (Fin n) h2.symm
  rw [hr] at h1
  exact SemidirectProduct.ext (Units.ext (SkewMonoidAlgebra.single_injective _ h1)) hr

end Group

section Values

/-- Value. On three strands, the transposition of the last two strands carries the exponential
`exp(u / 2)` of the chord between the first two strands to that of the chord between the first and
the last one. -/
theorem strandGroup_swap_mul :
    (inr (Equiv.swap 1 2) * inl (rMatrix ℚ 0 1) : StrandGroup ℚ (Fin 3)) =
      inl (rMatrix ℚ 0 2) * inr (Equiv.swap 1 2) := by
  rw [inr_mul_inl, permAut_apply, pullU_rMatrix_of_filter ℚ _ (a := (0 : Fin 3)) (b := 2)
    (by decide) (by decide) (by decide)]

/-- Non-example. On three strands the group is not the direct product: the transposition of the
last two strands does not commute with `exp(u / 2)` for the chord `u` between the first two. -/
theorem strandGroup_swap_mul_ne :
    (inr (Equiv.swap 1 2) * inl (rMatrix ℚ 0 1) : StrandGroup ℚ (Fin 3)) ≠
      inl (rMatrix ℚ 0 1) * inr (Equiv.swap 1 2) := by
  rw [strandGroup_swap_mul]
  intro h
  have h1 : rMatrix ℚ (0 : Fin 3) 2 = rMatrix ℚ 0 1 := inl_injective (mul_right_cancel h)
  have h2 := congrArg (fun x => GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1
    x.val) h1
  simp only [component_one_rMatrix] at h2
  have h3 := ChordAlgebra.smul_chord_add_eq_zero (R := ℚ) (x := -(algebraMap ℚ ℚ 2⁻¹))
    (y := algebraMap ℚ ℚ 2⁻¹) (z := 0) (by rw [h2]; module)
  norm_num at h3

end Values

/-! ### The associator on blocks -/

section Block

variable {R : Type*} [CommRing R] (Φ : (CompletedChordAlgebra R (Fin 3))ˣ)

/-- Value. On three strands, for the last two of them, the element `Φ_i` is `Φ`. -/
theorem blockAssociator_three : blockAssociator Φ 3 1 = Φ := by
  have h : BraidRep.cab 3 1 = (some : Fin 3 → Option (Fin 3)) := by decide
  exact (congrArg (fun f => pullU R f Φ) h).trans (pullU_some R Φ)

/-- Value. On four strands, for the two middle ones, the element `Φ_i` is `Φ ⊗ id`; for the last two
it is `Δ Φ`, where `Δ` doubles the first strand. -/
theorem blockAssociator_four :
    (blockAssociator Φ 4 1).val = addStrand R 3 Φ.val ∧
      (blockAssociator Φ 4 2).val = double R 0 Φ.val :=
  ⟨congrArg (fun f => pull R f Φ.val) (by decide), congrArg (fun f => pull R f Φ.val) (by decide)⟩

/-- Property. The element `Φ_i` depends multiplicatively on `Φ`. -/
theorem blockAssociator_mul (Ψ : (CompletedChordAlgebra R (Fin 3))ˣ) (n : ℕ) (i : Fin (n - 1)) :
    blockAssociator (Φ * Ψ) n i = blockAssociator Φ n i * blockAssociator Ψ n i :=
  map_mul _ Φ Ψ

/-- Value. For the first pair of strands the element `Φ_i` of an associator is `1`. -/
theorem blockAssociator_zero [Algebra ℚ R] (h : IsAssociator R Φ.val) (n : ℕ) (i : Fin (n - 1))
    (hi : i.val = 0) : blockAssociator Φ n i = 1 := by
  have hf : BraidRep.cab n i.val =
      fun a => (BraidRep.pair n i.val a).bind fun b => some ((0 : Fin 3).succAbove b) := by
    funext a
    unfold BraidRep.cab BraidRep.pair
    split_ifs <;> first | omega | rfl
  have h1 : pullU R (fun b => some ((0 : Fin 3).succAbove b)) Φ = 1 := Units.ext h.delete_zero
  rw [blockAssociator, hf, ← pullU_pullU, h1, map_one]

/-- Link. For the Knizhnik–Zamolodchikov associator the element `Φ_i` is the element `v` of Le,
Murakami and Ohtsuki: the value of the Knizhnik–Zamolodchikov series at the sum of the chords from
the strands before `i` to the strand `i` and at the chord between the strands `i` and `i + 1`, both
divided by `2 π i`. -/
theorem blockAssociator_kzAssociator {m : ℕ} (k : Fin m) :
    (blockAssociator kzAssociator_isAssociator.unit (m + 1) k).val = vElement k := by
  refine (KohnoDrinfeld.toCompleted_phiAt (m + 1) k).symm.trans (GradedCompletion.ext fun d => ?_)
  have h : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ((KohnoDrinfeld.fan (m + 1) k : ChordAlgebra.horizontalPart ℂ (Fin (m + 1)) 1) :
        ChordAlgebra ℂ (Fin (m + 1))) =
      (leftChords k.castSucc k.castSucc : ChordAlgebra.degreePart ℂ (Fin (m + 1)) 1) := by
    rw [leftChords, Submodule.coe_sum]
    change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      ChordAlgebra.chordSum ℂ (KohnoDrinfeld.left (m + 1) k) = _
    rw [ChordAlgebra.chordSum, Finset.smul_sum]
    rfl
  rw [CompletedHorizontalAlgebra.component_toCompleted]
  unfold KohnoDrinfeld.phiAt KohnoDrinfeld.phi vElement evalPair
  rw [GradedCompletion.component_map, GradedCompletion.component_map, h]
  rfl

end Block

/-- Value. On four strands, for the last two of them and for `Φ = exp(u / 2)` with `u` the chord
between the first two of three strands, the term of degree one of `Φ_i` is half the sum of the two
chords from the strands of the block to the strand `i`. -/
theorem blockAssociator_chord :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 4)) 1
        (blockAssociator (rMatrix ℚ (0 : Fin 3) 1) 4 2).val =
      (2⁻¹ : ℚ) • (ChordAlgebra.of ℚ (Fin 4) (Diagram.chord 0 2) +
        ChordAlgebra.of ℚ (Fin 4) (Diagram.chord 1 2)) := by
  change GradedCompletion.component _ 1 (pull ℚ (BraidRep.cab 4 2) (rMatrix ℚ (0 : Fin 3) 1).val) = _
  rw [component_pull, component_one_rMatrix, map_smul, ChordAlgebra.pull_of_chord ℚ _ (by decide),
    show Finset.univ.filter (fun c => BraidRep.cab 4 2 c = some 0) = {0, 1} by decide,
    show Finset.univ.filter (fun c => BraidRep.cab 4 2 c = some 1) = {2} by decide,
    Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton]
  rfl

/-- Property. An associator represents the braid group on `n` strands in the group of the pairs: the
generator `σ i` goes to `Φ_i⁻¹ * (exp(u / 2) * s) * Φ_i`, where `u` is the chord between the strands
`i` and `i + 1` and `s` is their transposition. -/
theorem exists_braidGroup_strandGroup {R : Type*} [CommRing R] [Algebra ℚ R]
    {Φ : (CompletedChordAlgebra R (Fin 3))ˣ} (h : IsAssociator R Φ.val) (n : ℕ) :
    ∃ ρ : BraidGroup n →* StrandGroup R (Fin n), ∀ i,
      ρ (σ i) = inl (blockAssociator Φ n i)⁻¹ *
        (inl (rMatrix R (KohnoDrinfeld.left n i) (KohnoDrinfeld.right n i)) * inr (adjSwap n i)) *
          inl (blockAssociator Φ n i) := by
  refine ⟨braidRep h n, fun i => ?_⟩
  have hΦ : h.unit = Φ := Units.ext rfl
  rw [braidRep, braidRepOfPair_σ, BraidRep.gen, hΦ, map_inv,
    pullU_rMatrix_of_filter R _ (by decide) (KohnoDrinfeld.filter_pair_zero n i)
      (KohnoDrinfeld.filter_pair_one n i)]
  rfl

end Published3
