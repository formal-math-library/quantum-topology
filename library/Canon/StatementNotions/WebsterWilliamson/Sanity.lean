import Canon.Lemmas.FurtherTheory.SingularSoergel.BraidInvariance
import Canon.Lemmas.FurtherNotions.Chromatographic.Convergence
import Canon.Lemmas.FurtherNotions.Chromatographic.SpectralSequence
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Diagonalisable
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.Pieces
import Canon.Lemmas.Soergel.Coloured.Stabilisation
import Canon.Lemmas.Soergel.EulerFinite
import Canon.Lemmas.Soergel.MinimalEquiv
import Canon.Lemmas.Soergel.TwoStrandTower
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Normalisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.EulerCharacteristic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frames
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.DirectHypercohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PolynomialCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Positions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TripleHomology
import Canon.StatementNotions.WebsterWilliamson

/-!
# Values of the geometric invariant of Webster and Williamson

Up to a shift of its degrees the invariant of a braid word depends on the closure of the word alone,
and its Euler characteristic is the HOMFLY-PT polynomial. Its dimensions are computed for the
unlinks, for the two crossings of two strands and for the torus knots of type `(2, 2 r + 1)`.
-/

namespace WebsterWilliamson

open Braid CategoryTheory Limits FurtherTheory.SingularSoergel Soergel
open LaurentPolynomial (T)
open scoped lp Manifold

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

/-- If the closures of two braid words are isotopic, then the invariants of the words agree up to a
shift of the three degrees. -/
theorem exists_shift_homology {n n' m : ℕ} (w : List (Fin (n - 1) × Bool))
    (w' : List (Fin (n' - 1) × Bool)) (f : Fin m → Fin n) (f' : Fin m → Fin n')
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : IsLabelledClosure w f L) (hL' : IsLabelledClosure w' f' L') (h : L.IsotopicB L') :
    ∃ a b c : ℤ, ∀ j k l : ℤ,
      Nonempty (homology n w j k l ≃ₗ[ℂ] homology n' w' (j + a) (k + b) (l + c)) := by
  have e {n : ℕ} (w : List (Fin (n - 1) × Bool)) (j k l : ℤ) : Nonempty (homology n w j k l ≃ₗ[ℂ]
      Singular.colouredHomology ℂ (fun _ : Fin n => 1) w (endColours_const w 1)
        (-l) (j - k) (-k)) := by
    obtain ⟨φ⟩ := nonempty_homology_equiv n w j k l
    have h := Singular.nonempty_colouredHomology_unit_equiv ℂ w (endColours_const w 1)
      (-l) (j - k) (-k)
    rw [show j - k - 2 * -k = j + k by ring] at h
    exact h.map (φ.trans ·.symm)
  obtain ⟨a, b, c, H⟩ := Singular.exists_shift_colouredHomology_of_hasCabledSeries
    (blockMoves (K := ℂ))
    (Singular.hasCabledSeries ℂ _ (fun _ => le_rfl) w' (endColours_const w' 1))
    (Singular.hasCabledSeries ℂ _ (fun _ => le_rfl) w (endColours_const w 1))
    f' f L' L hL' hL h.symm fun _ => rfl
  refine ⟨b - c, -c, -a, fun j k l => ?_⟩
  obtain ⟨e₁⟩ := e w j k l
  obtain ⟨e₂⟩ := H (-l) (j - k) (-k)
  obtain ⟨e₃⟩ := e w' (j + (b - c)) (k + -c) (l + -a)
  rw [show -(l + -a) = -l + a by ring, show j + (b - c) - (k + -c) = j - k + b by ring,
    show -(k + -c) = -k + c by ring] at e₃
  exact ⟨(e₁.trans e₂).trans e₃.symm⟩

section

variable (n : ℕ) (w : List (Fin (n - 1) × Bool)) (j k l : ℤ)

/-- The invariant is the triply graded homology of the Rouquier complex of the word with its letters
inverted, in the normalisation of Elias and Hogancamp. -/
theorem nonempty_homology_equiv_HHH : Nonempty (homology n w j k l ≃ₗ[ℂ]
    HHH (rouquierEH ℂ n (flipLetters w)) (j - k - 2 * n) (n + k) (-l)) :=
  OpenBraid.nonempty_closure_homology_equiv_HHH (L := homology.walls n w) (List.map_ofFn ..) _ _
    (by ring) (by ring)

/-- The dimensions of the invariant. -/
theorem finrank_homology_eq : Module.finrank ℂ (homology n w j k l) =
    Module.finrank ℂ (HHH (rouquierEH ℂ n (flipLetters w)) (j - k - 2 * n) (n + k) (-l)) :=
  (nonempty_homology_equiv_HHH n w j k l).some.finrank_eq

/-- The parts of the invariant have finite dimension. -/
theorem finite_homology : Module.Finite ℂ (homology n w j k l) := by
  have := (finite_tripleHomology_rouquierEH (K := ℂ) (flipLetters w)).1
  exact .equiv ((nonempty_homology_equiv_HHH n w j k l).some.trans
    (HHH.equivTripleHomology ..)).symm

end

/-- **The Euler characteristic of the invariant** is the HOMFLY-PT polynomial of the closure of the
word with its letters inverted. The unit `u` of the ring of Laurent series is `q - q⁻¹`. -/
theorem exists_series_eq_homflyPT {n : ℕ} (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool))
    (u : (LaurentSeries (LaurentPolynomial ℤ))ˣ)
    (hu : (u : LaurentSeries (LaurentPolynomial ℤ)) =
      HahnSeries.single 1 1 - HahnSeries.single (-1) 1) :
    ∃ χ : LaurentSeries (LaurentPolynomial ℤ),
      (∀ m : ℤ, χ.coeff m = ∑ᶠ x : ℤ × ℤ,
        (((x.1 + x.2).negOnePow : ℤ) *
          (Module.finrank ℂ (homology n w (m - n - x.1) x.1 x.2) : ℤ)) •
            (T (Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) -
              n - 2 * x.1) : LaurentPolynomial ℤ)) ∧
      (u : LaurentSeries (LaurentPolynomial ℤ)) * χ =
        HahnSeries.C (T 1 - T (-1)) * LaurentPolynomial.eval₂ HahnSeries.C u
          (LinkPoly.homflyPT (closureDiagram (flipLetters w))
            (closureOrientation (flipLetters w))) := by
  refine ⟨_, fun m ↦ ?_, eulerCharacteristic_rouquierEH_mul_eq_homflyPT ℂ hn (flipLetters w) u hu⟩
  rw [coeff_eulerCharacteristic_rouquierEH, eulerCoeff]
  have he : Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n
      (FreeGroup.mk (flipLetters w)))) = -Multiplicative.toAdd (BraidGroup.exponentSum n
        (BraidGroup.mk n (FreeGroup.mk w))) := by
    rw [BraidGroup.toAdd_exponentSum_mk, BraidGroup.toAdd_exponentSum_mk, flipLetters,
      List.countP_map, List.countP_map]
    simp [Function.comp_def]
  refine (finsum_comp_equiv ((Equiv.neg ℤ).prodCongr (Equiv.neg ℤ))).symm.trans
    (finsum_congr fun x ↦ ?_)
  have h := (HHH.equivTripleHomology (rouquierEH ℂ n (flipLetters w)) (m - n - x.1 - x.1 - 2 * n)
    (n + x.1) (-x.2)).finrank_eq
  rw [← finrank_homology_eq, show (n : ℤ) - (n + x.1) = -x.1 by ring,
    show m - n - x.1 - x.1 - 2 * n + 2 * (n + x.1) = m - n by ring] at h
  change (((-x.1 + -x.2).negOnePow : ℤ) * (Module.finrank ℂ (tripleHomology
    (rouquierEH ℂ n (flipLetters w)) (-x.1) (m - n) (-x.2)) : ℤ)) •
      (T (2 * -x.1 - n - _) : LaurentPolynomial ℤ) = _
  rw [h, he, ← neg_add, Int.negOnePow_neg]
  congr 2
  ring

/-- The invariant of the trivial braid on `n` strands, whose closure is the unlink: it has the
dimensions of the tensor product of a polynomial ring in `n` variables, with `j = 2`, and an
exterior algebra on `n` generators, with `j = 1` and `k = -1`. -/
theorem finrank_homology_nil (n : ℕ) (j k l : ℤ) :
    Module.finrank ℂ (homology n [] j k l) =
      if l = 0 ∧ -n ≤ k ∧ 0 ≤ j + k ∧ Even (j + k) then
        n.choose (n + k).toNat * n.multichoose ((j + k) / 2).toNat
      else 0 := by
  rw [finrank_homology_eq]
  change Module.finrank ℂ (HHH (regular ℂ n) _ _ _) = _
  rw [HHH.finrank_regular_eq, show j - k - 2 * n + 2 * (n + k) = j + k by ring]
  refine if_congr ?_ rfl rfl
  simp only [Int.even_iff]
  omega

/-- The invariant of one positive crossing of two strands, whose closure is the unknot: that of the
trivial braid on one strand, with the degree `j` lowered by one. -/
theorem finrank_homology_crossing (j k l : ℤ) :
    Module.finrank ℂ (homology 2 [(0, true)] j k l) =
      if l = 0 ∧ (k = 0 ∨ k = -1) ∧ -1 ≤ j + k ∧ Odd (j + k) then 1 else 0 := by
  rw [finrank_homology_eq]
  change Module.finrank ℂ (HHH (rouquierEH ℂ 2 [(0, false)]) _ _ _) = _
  rw [Crossing.finrank_HHH_rouquierEH_inverse_crossing]
  refine if_congr ?_ rfl rfl
  simp only [Int.odd_iff]
  push_cast
  omega

/-- The invariant of one negative crossing of two strands, whose closure is the unknot: that of the
trivial braid on one strand, with the degrees `k` and `l` lowered by one. -/
theorem finrank_homology_inverse_crossing (j k l : ℤ) :
    Module.finrank ℂ (homology 2 [(0, false)] j k l) =
      if l = -1 ∧ (k = -1 ∨ k = -2) ∧ -1 ≤ j + k ∧ Odd (j + k) then 1 else 0 := by
  rw [finrank_homology_eq]
  change Module.finrank ℂ (HHH (rouquierEH ℂ 2 [(0, true)]) _ _ _) = _
  rw [Crossing.finrank_HHH_rouquierEH_crossing]
  refine if_congr ?_ rfl rfl
  simp only [Int.odd_iff]
  push_cast
  omega

/-- The invariant of `2 r + 1` negative crossings of two strands, whose closure is a torus knot of
type `(2, 2 r + 1)`. -/
theorem finrank_homology_torusKnot (r : ℕ) (j k l : ℤ) :
    Module.finrank ℂ (homology 2 (List.replicate (2 * r + 1) (0, false)) j k l) =
      (if Odd l ∧ -(2 * r + 1) ≤ l ∧ l ≤ -1 ∧ (k = -1 ∨ k = -2) ∧ 2 * r + 1 + 2 * l ≤ j + k ∧
        Odd (j + k) then 1 else 0) +
      (if Odd l ∧ -(2 * r + 1) < l ∧ l ≤ -1 ∧ (k = 0 ∨ k = -1) ∧ 2 * r - 1 + 2 * l ≤ j + k ∧
        Odd (j + k) then 1 else 0) := by
  have hw : flipLetters (n := 2) (List.replicate (2 * r + 1) (0, false)) =
      List.replicate (2 * r + 1) (0, true) := List.map_replicate ..
  have hs : ((List.replicate (2 * r + 1) ((0 : Fin (2 - 1)), true)).map
      fun x => if x.2 then (1 : ℤ) else -1).sum = 2 * r + 1 := by simp
  rw [finrank_homology_eq, hw, Crossing.finrank_HHH_rouquierEH_eq, hs,
    (rouquierHM_replicate_htpyEquiv ℂ 2 0 (2 * r)).homotopyEquivalent.finrank_HHH_eq,
    TwoStrand.finrank_HHH_minimalTower, Crossing.finrank_HHH_positiveHM,
    Crossing.finrank_HHH_positiveHM, Crossing.finrank_HHH_negativeHM]
  simp only [Int.even_iff, Int.odd_iff]
  push_cast
  simp only [true_and]
  split_ifs <;> omega

variable (n : ℕ) (w : List (Fin (n - 1) × Bool)) {j k l : ℤ}

/-- The space of the diagram is a homotopy quotient: the invertible numbers on the edges act freely
on the points, and the vectors form a contractible space. The Frobenius map comes from the points.
-/
theorem isHomotopyQuotient_diagram :
    (∀ (t : edgeGroup w) (x : DiagramPoint w), t • x = x → t = 1) ∧
      ContractibleSpace (Fin (w.length + 1) → Fin n → {z : ℓ²(ℕ, ℂ) // z ≠ 0}) ∧
      ∀ x : DiagramPoint w, homology.diagramFrobenius n w (Quotient.mk _ x) =
        Quotient.mk _ x.frobenius := by
  have e : {v : Fin 1 → ℓ²(ℕ, ℂ) // LinearIndependent ℂ v} ≃ₜ {z : ℓ²(ℕ, ℂ) // z ≠ 0} :=
    (Homeomorph.funUnique (Fin 1) _).subtype fun _ ↦ linearIndependent_unique_iff
  have := e.symm.contractibleSpace
  refine ⟨fun t x h ↦ Subtype.ext (funext fun a ↦ funext fun q ↦ Units.ext ?_), inferInstance,
    fun _ ↦ rfl⟩
  have h' : (t.1 a q : ℂ) • (x.2 a q).1 = (1 : ℂ) • (x.2 a q).1 :=
    (congrArg (fun y : DiagramPoint w ↦ (y.2 a q).1) h).trans (one_smul _ _).symm
  exact smul_left_injective ℂ (x.2 a q).2 h'

open FrobeniusSheaf homology in
/-- **The invariant is the second page of the chromatographic spectral sequence.** The mixed sheaf
of a diagram has a finite filtration with subquotients `S`, whose graded pieces are the terms of the
chromatographic complex. In the spectral sequence of its hypercohomology, the part of weight `j - k`
of the second page in place `(l, -j)` is the part of index `(j, k, l)` of the invariant. The terms
of the late pages are the quotients of a filtration of the hypercohomology of the mixed sheaf. -/
theorem exists_chromatographicSequence :
    ∃ S : Triangulated.SpectralObject
        (DerivedCategory.Plus (FrobeniusSheaf (diagramFrobenius n w))) ℤ,
      (∃ a b, ∀ {s t : ℤ} (f : s ⟶ t), s ≤ a → b ≤ t → Nonempty (S.ω₁.obj (.mk₁ f) ≅
        (extension (crossings n w)).obj (twistedConstant _ w.length))) ∧
      (∀ {s t : ℤ} (f : s ⟶ t), s + 1 = t → Nonempty (S.ω₁.obj (.mk₁ f) ≅
        ((chromatographicComplex (crossings n w) (twistedConstant _ w.length)).1.X (-t))⟦t⟧)) ∧
      (∀ j k l, Nonempty (WebsterWilliamson.homology n w j k l ≅ (weightPart (j - k)).obj
        (((S.spectralSequence (hypercohomology _ 0)).page 2).X (l, -j)))) ∧
      ∀ j, ∃ G : ℤ →o Subobject ((hypercohomology _ j).obj
          ((extension (crossings n w)).obj (twistedConstant _ w.length))),
        (∃ s, G s = ⊥) ∧ (∃ s, G s = ⊤) ∧ ∃ N, ∀ (r : ℤ) (hr : 1 ≤ r), N ≤ r → ∀ s,
          Nonempty (((S.spectralSequence (hypercohomology _ 0)).page r).X (s, -j - s) ≅
            cokernel ((G (s - 1)).ofLE (G s) (G.monotone (by lia)))) := by
  have H := FurtherNotions.exists_chromatographicSequence (crossings n w)
    (twistedConstant _ w.length) (FurtherNotions.WebsterWilliamson.isDiagonalisable_diagram w _)
  obtain ⟨S, hF, hW, h⟩ := H
  exact ⟨S, hF, hW, fun j k l ↦
    ⟨(FurtherNotions.WebsterWilliamson.nonempty_secondPage_diagram_iso w _ _ _ _ _).some.symm ≪≫
      (h _ (j - k) _).some⟩,
    FurtherNotions.exists_filtration (chromatographicComplex _ _).2 hF hW (hypercohomology _ 0)⟩

open FrobeniusSheaf homology Finset in
/-- **The terms of the chromatographic complex are pure of weight zero.** They are direct sums of
constant sheaves on intersections of walls, shifted by `m` and twisted by `m / 2`. The number of
negative letters of such a set of walls minus the number of positive ones is the degree. -/
theorem nonempty_chromatographicComplex_iso (p : ℤ)
    (Z : Finset (Fin w.length) → {S : Set (DiagramSpace w) // diagramFrobenius n w ⁻¹' S = S})
    (hZ : ∀ J y, y ∈ (Z J).1 ↔ ∀ a ∈ J, y ∈ DiagramSpace.wall a) :
    Nonempty ((chromatographicComplex (crossings n w) (twistedConstant _ w.length)).1.X p ≅
      ⨁ fun J : {J : Finset (Fin w.length) // ∑ a ∈ J, (if (w.get a).2 then -1 else 1) = p} ↦
        (FrobeniusSheaf.restrict (Z J.1)).rightDerivedFunctorPlus.obj
          (twistedConstant _ (w.length - 2 * #{a ∈ J.1 | (w.get a).2}))) := by
  obtain rfl : Z = fun J ↦ (FurtherNotions.WebsterWilliamson.interClosed
      FurtherNotions.WebsterWilliamson.wall J).toSet :=
    funext fun J ↦ Subtype.ext (Set.ext fun y ↦
      (hZ J y).trans (FurtherNotions.WebsterWilliamson.mem_interClosed_wall J y).symm)
  exact FurtherNotions.WebsterWilliamson.nonempty_piece_iso_biproduct _ _ p

/-- The hypercohomology of the sheaf of the closure is the cohomology of the closed braid, with its
Frobenius map. -/
theorem nonempty_hypercohomology_closureSheaf_iso (r : ℤ) :
    Nonempty ((FrobeniusSheaf.hypercohomology _ r).obj (homology.closureSheaf n w) ≅
      (FrobeniusSheaf.hypercohomology (TopCat.ofHom (ClosedBraid.frobenius (w := w))) r).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (FrobeniusSheaf.constant _))) :=
  ⟨(FrobeniusSheaf.hypercohomologyDirectImageIso (φ := TopCat.ofHom ClosedBraid.frobenius)
    (ψ := homology.braidFrobenius n w) (TopCat.ofHom ClosedBraid.cut)
    (TopCat.hom_ext (ContinuousMap.ext ClosedBraid.cut_frobenius)) r).app _⟩

/-- The invariant is zero outside the positions of the letters. -/
theorem isZero_homology_of_letters
    (h : l < -(w.countP (!·.2) : ℤ) ∨ (w.countP (·.2) : ℤ) < l) : IsZero (homology n w j k l) := by
  have h₁ := countP_ofFn_get w (fun a ↦ (⟨OpenBraid.wall a, OpenBraid.preimage_wall a⟩ :
    FrobeniusSheaf.InvariantClosed (homology.braidFrobenius n w))) id
  have h₂ := countP_ofFn_get w (fun a ↦ (⟨OpenBraid.wall a, OpenBraid.preimage_wall a⟩ :
    FrobeniusSheaf.InvariantClosed (homology.braidFrobenius n w))) not
  simp only [id] at h₁
  refine ShortComplex.isZero_homology_of_isZero_X₂ _
    ((FrobeniusSheaf.hypercohomology _ _ ⋙ weightPart _).map_isZero
      (FrobeniusSheaf.isZero_localComplex (homology.walls n w) (homology.closureSheaf n w) ?_))
  rw [homology.walls, h₁, h₂]
  lia

/-- There is no part of a weight below the degree. -/
theorem isZero_homology_of_pos (hk : 0 < k) : IsZero (homology n w j k l) := by
  have := subsingleton_hochschildHomology_of_degree (rouquierEK ℂ n w) (j + k -
    Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))))
      (-l) (.inl (neg_lt_zero.2 hk))
  have := subsingleton_tripleHomology (rouquierEK ℂ n w) (-k) (j + k -
    Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))))
      (-l)
  obtain ⟨φ⟩ := nonempty_homology_equiv n w j k l
  have := φ.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end WebsterWilliamson
