import Canon.Lemmas.Links3.Soergel.CochainSum
import Canon.Lemmas.Soergel.Yified.XIdentification
import Canon.Published3.Soergel.HomComplex
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Tests for the complex of homomorphisms between complexes of bimodules

* In internal degree zero it is Mathlib's complex of homomorphisms between the cochain complexes in
  the category of graded bimodules, and in degree `a` that to the shift by `a`.
* It contains the identity, and its differential satisfies the Leibniz rule for the composition.
* Its cycles are the chain maps and its boundaries the null-homotopic ones. Its homology depends on
  the homotopy types alone.
* The endomorphisms of the polynomial ring are the multiplications by polynomials.
* Between the Rouquier complexes of one braid there is no homology in nonzero degrees. Between the
  polynomial ring and its shifts in the homological degree there is.
* If the endomorphisms of a bounded complex have no homology in nonzero degrees, then all its
  y-ifications are homotopy equivalent.
-/

namespace Published3.Soergel.HomComplexSanity

open CategoryTheory
open _root_.Soergel _root_.Soergel.BimoduleComplex Checks.SoergelComplexes CochainSum
open CochainComplex.HomComplex (Cochain)

variable {k : Type} [CommRing k] {n : ℕ} {M M' N N' : BimoduleComplex k n} {a q : ℤ}

/-- The differential is the supercommutator with the differentials of the two complexes. -/
theorem d_apply (f : homPiece M N a q) :
    ((homComplex M N a).d q (q + 1) f : homPiece M N a (q + 1)) =
      ⟨N.d ∘ₗ f.1 - ((q.negOnePow : ℤ) : k) • f.1 ∘ₗ M.d, isBimodHom_supercommutator f.2⟩ := by
  have h := CochainComplex.of_d (fun q => ModuleCat.of k (homPiece M N a q)) (fun q =>
    ModuleCat.ofHom ((supercommutator M N q).restrict fun _ hf => isBimodHom_supercommutator hf)) q
  exact congrArg (fun φ => φ f) h

/-- **Mathlib's complex of homomorphisms.** For two cochain complexes in the category of graded
bimodules it is the part of internal degree zero. -/
theorem nonempty_iso (C D : CochainComplex (GradedBimodule k n) ℤ) :
    Nonempty (CochainComplex.HomComplex C D ≅
      ((forget₂ (ModuleCat k) AddCommGrpCat).mapHomologicalComplex _).obj
        (homComplex (total C) (total D) 0)) := by
  let e (q : ℤ) : Cochain C D q ≃ homPiece (total C) (total D) 0 q :=
    Equiv.ofBijective (fun z => ⟨toLinear z, isBimodHom_toLinear z⟩)
      ⟨fun z w h => toLinear_injective (congrArg Subtype.val h), fun f =>
        (exists_toLinear_eq f.2).imp fun z hz => Subtype.ext hz⟩
  let e' (q : ℤ) : Cochain C D q ≃+ homPiece (total C) (total D) 0 q :=
    { e q with map_add' := fun z w => Subtype.ext (toLinear_add z w) }
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun q => (e' q).toAddCommGrpIso) fun q r h => ?_⟩
  obtain rfl : q + 1 = r := h
  ext z
  exact (d_apply (e q z)).trans (Subtype.ext ((congrArg₂ (· - ·) rfl
    (Int.cast_smul_eq_zsmul k _ _)).trans (toLinear_δ z).symm))

/-- The homomorphisms that raise the internal degree by `a` are those of internal degree zero to the
shift by `a`. -/
theorem mem_homPiece_iff_shift {f : M.carrier →ₗ[k] N.carrier} :
    f ∈ homPiece M N a q ↔
      (show M.carrier →ₗ[k] (N.shift (-a) 0).carrier from f) ∈ homPiece M (N.shift (-a) 0) 0 q := by
  refine ⟨fun h => ⟨h.xl, h.xr, fun b c m hm => ?_⟩, fun h => ⟨h.xl, h.xr, fun b c m hm => ?_⟩⟩
  · change f m ∈ N.piece (b + 0 - -a) (c + q - 0)
    simpa using h.mem b c m hm
  · have h' : f m ∈ N.piece (b + 0 - -a) (c + q - 0) := h.mem b c m hm
    simpa using h'

/-- The identity of a complex, bounded or not, belongs to its complex of endomorphisms. -/
theorem id_mem_homPiece : LinearMap.id ∈ homPiece M M 0 0 :=
  IsBimodHom.id M

/-- The **Leibniz rule** for the composition of homomorphisms. -/
theorem supercommutator_comp {P : BimoduleComplex k n} {b r : ℤ} (g : homPiece N P b r)
    (f : homPiece M N a q) :
    supercommutator M P (r + q) (g.1 ∘ₗ f.1) =
      supercommutator N P r g.1 ∘ₗ f.1 +
        ((r.negOnePow : ℤ) : k) • g.1 ∘ₗ supercommutator M N q f.1 := by
  ext m
  simp [supercommutator, Int.negOnePow_add, smul_sub, mul_smul]

/-- The cycles of the complex of homomorphisms are the chain maps. -/
theorem d_eq_zero_iff (f : homPiece M N a q) :
    (homComplex M N a).d q (q + 1) f = 0 ↔ IsChainMap M N a q f.1 := by
  refine ⟨fun h => ⟨f.2, fun m => sub_eq_zero.1 (LinearMap.congr_fun
    (congrArg Subtype.val ((d_apply f).symm.trans h)) m)⟩, fun h => (d_apply f).trans
      (Subtype.ext (LinearMap.ext fun m => sub_eq_zero.2 (h.d_apply m)))⟩

/-- The boundaries of the complex of homomorphisms are the null-homotopic maps. -/
theorem exists_d_eq_iff (f : homPiece M N a (q + 1)) :
    (∃ g : homPiece M N a q, (homComplex M N a).d q (q + 1) g = f) ↔
      IsNullHtpy M N a (q + 1) f.1 := by
  have h (g : M.carrier →ₗ[k] N.carrier) :
      N.d ∘ₗ g - ((q.negOnePow : ℤ) : k) • g ∘ₗ M.d = f.1 ↔
        ∀ m, f.1 m = N.d (g m) + (((q + 1).negOnePow : ℤ) : k) • g (M.d m) := by
    simp only [LinearMap.ext_iff, negOnePow_add_one_cast, neg_smul, ← sub_eq_add_neg,
      eq_comm (a := f.1 _)]
    rfl
  rw [IsNullHtpy, add_sub_cancel_right]
  exact ⟨fun ⟨g, hg⟩ => ⟨g.1, g.2, (h g.1).1 (congrArg Subtype.val ((d_apply g).symm.trans hg))⟩,
    fun ⟨g, hg, hf⟩ => ⟨⟨g, hg⟩, (d_apply ⟨g, hg⟩).trans (Subtype.ext ((h g).2 hf))⟩⟩

/-- The complex of homomorphisms has no homology where all chain maps are null-homotopic. -/
theorem exactAt_iff : (homComplex M N a).ExactAt q ↔ NullHom M N a q := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by ring⟩
  rw [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  exact ⟨fun h f hf => (exists_d_eq_iff ⟨f, hf.toIsBimodHom⟩).1 (h _ ((d_eq_zero_iff _).2 hf)),
    fun h f hf => (exists_d_eq_iff f).2 (h _ ((d_eq_zero_iff f).1 hf))⟩

/-- The homology depends on the homotopy types of the two complexes alone. -/
theorem exactAt_congr (hM : M.HomotopyEquivalent M') (hN : N.HomotopyEquivalent N') :
    (homComplex M N a).ExactAt q ↔ (homComplex M' N' a).ExactAt q := by
  simp only [exactAt_iff,
    NullHom.htpyEquiv_left_iff (htpyEquiv_iff_homotopyEquivalent.mpr hM),
    NullHom.htpyEquiv_right_iff (htpyEquiv_iff_homotopyEquivalent.mpr hN)]

/-- The endomorphisms of the polynomial ring of internal degree `a` are the multiplications by the
polynomials of degree `a`. -/
theorem mem_homPiece_regular {f : MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k} :
    f ∈ homPiece (regular k n) (regular k n) a 0 ↔
      ∃ p ∈ polyPiece k n a, f = LinearMap.mulLeft k p := by
  constructor
  · intro hf
    refine ⟨f 1, ?_, LinearMap.ext fun r => ?_⟩
    · have h := IsBimodHom.mem hf 0 0 _ ofPoly_one_mem_piece
      rwa [zero_add, zero_add, regular_piece_zero] at h
    · induction r using MvPolynomial.induction_on with
      | C c =>
        rw [← mul_one (MvPolynomial.C c), ← MvPolynomial.smul_eq_C_mul, map_smul, map_smul,
          LinearMap.mulLeft_apply, mul_one]
      | add r s hr hs => rw [map_add, map_add, hr, hs]
      | mul_X r i hr =>
        have h : f (MvPolynomial.X i * r) = MvPolynomial.X i * f r := IsBimodHom.xl hf i r
        rw [mul_comm r, h, hr, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_left_comm]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun i m => mul_left_comm p (MvPolynomial.X i) (m : MvPolynomial (Fin n) k),
      fun i m => mul_left_comm p (MvPolynomial.X i) (m : MvPolynomial (Fin n) k),
      fun b c m hm => ?_⟩
    rcases eq_or_ne c 0 with rfl | hc
    · rw [regular_piece_zero] at hm
      rw [add_zero, regular_piece_zero, add_comm]
      exact mul_mem_polyPiece k n a b p m hp hm
    · rw [regular_piece_of_ne _ _ _ hc, Submodule.mem_bot] at hm
      have h0 : LinearMap.mulLeft k p (m : MvPolynomial (Fin n) k) = 0 :=
        (congrArg (p * ·) hm).trans (mul_zero p)
      exact h0 ▸ zero_mem ((regular k n).piece (b + a) (c + 0))

/-- The polynomial ring has no endomorphisms of nonzero homological degree. -/
theorem homPiece_regular_of_ne (hq : q ≠ 0) :
    homPiece (regular k n) (regular k n) a q = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf =>
    Internal.ext_of_isInternal _ (isInternal_polyPiece k n) fun b r hr => ?_
  have h := IsBimodHom.mem hf b 0 r (by rwa [regular_piece_zero])
  rwa [zero_add, regular_piece_of_ne _ _ _ hq, Submodule.mem_bot] at h

/-- **Invertible complexes.** Between two complexes that are homotopy equivalent to the Rouquier
complex of one braid the homomorphisms have no homology in nonzero degrees. -/
theorem exactAt_of_htpyEquiv (β : Braid.BraidGroup n)
    (hM : HtpyEquiv (rouquierBraid k n β) M) (hN : HtpyEquiv (rouquierBraid k n β) N)
    (hq : q ≠ 0) : (homComplex M N a).ExactAt q := by
  refine exactAt_iff.2 ((NullHom.htpyEquiv_right_iff hN).mp
    ((NullHom.htpyEquiv_left_iff hM).mp fun f hf => ?_))
  refine isNullHtpy_of_tensorRight (htpyEquiv_rouquierBraid_inv_mul k n β) hf ?_
  exact (NullHom.htpyEquiv_right_iff (htpyEquiv_rouquierBraid_mul_inv k n β)).mpr
    ((NullHom.htpyEquiv_left_iff (htpyEquiv_rouquierBraid_mul_inv k n β)).mpr
      (nullHom_regular hq)) _ (hf.tensorRight _)

/-- The complex `R(-1) → B_i` of a negative crossing has no endomorphisms of nonzero degree up to
homotopy, though it has other maps of degree `-1`. -/
theorem exactAt_crossing (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1)) (a : ℤ) {q : ℤ}
    (hq : q ≠ 0) : (homComplex (negativeEH k n i) (negativeEH k n i) a).ExactAt q :=
  have h := (htpyEquiv_rouquierBraid_mk k n [(i, false)]).trans
    (HtpyEquiv.rightUnit (negativeEH k n i))
  exactAt_of_htpyEquiv _ h h hq

/-- If the endomorphisms of a bounded complex have no homology in negative degrees, then all its
y-ifications for one permutation are homotopy equivalent. -/
theorem homotopyEquivalent_yification {A : ℕ} (hM : ∀ a b : ℤ, (A : ℤ) < |b| → M.piece a b = ⊥)
    (h : ∀ a, ∀ q < 0, (homComplex M M a).ExactAt q) {σ : Equiv.Perm (Fin n)}
    (Y Y' : Yification M σ) : Y.HomotopyEquivalent Y' :=
  Y.homotopyEquivalent ⟨A, hM⟩ (fun a q hq => exactAt_iff.1 (h a q hq)) Y'

/-- The identity of the polynomial ring is a map of degree `-e` from its shift by `e`, and it is not
null-homotopic. -/
theorem not_exactAt_shift [Nontrivial k] (e : ℤ) :
    ¬ (homComplex ((regular k n).shift 0 e) (regular k n) 0).ExactAt (-e) := by
  intro h
  let f : ((regular k n).shift 0 e).carrier →ₗ[k] (regular k n).carrier :=
    LinearMap.id (M := (regular k n).carrier)
  let o : ((regular k n).shift 0 e).carrier := (1 : MvPolynomial (Fin n) k)
  have hd : ∀ m, ((regular k n).shift 0 e).d m = 0 :=
    LinearMap.congr_fun (shift_d_eq_zero (regular k n) 0 e rfl)
  obtain ⟨g, -, hg⟩ := exactAt_iff.1 h f
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun p q m hm => by
      have hm' : m ∈ (regular k n).piece (p - 0) (q - e) := hm
      rwa [sub_zero, sub_eq_add_neg, ← add_zero p] at hm'⟩, fun m => by
        rw [hd, map_zero, smul_zero]
        rfl⟩
  have h1 := hg o
  rw [hd, map_zero, smul_zero, add_zero] at h1
  exact one_ne_zero (α := MvPolynomial (Fin n) k) h1

end Published3.Soergel.HomComplexSanity
